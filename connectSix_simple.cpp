#include <iostream>
#include <string>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <algorithm>
#include <cmath>
#include <chrono>
#include <array>
#include <random>

#define GRIDSIZE 15
#define grid_blank 0
#define grid_black 1
#define grid_white -1
#define INF 1e9

using namespace std;

// =================== 全局常量 ===================
constexpr array<pair<int, int>, 4> DIR = { {{1,0}, {0,1}, {1,1}, {1,-1}} };
const int CENTER = GRIDSIZE / 2;
const int DEPTH = 2, WIDTH = 15, OUT_TIME = 998;
int currBotColor;
int gridInfo[GRIDSIZE][GRIDSIZE] = { 0 };

struct Point { int x, y; int score; int dist; };
struct Move { Point a, b; int Delta; };
Move BestMove;

// =================== 置换表 ===================
namespace TranspositionTable {
    const size_t TT_SIZE = 1 << 20;
    enum Flag { EXACT, LOWERBOUND, UPPERBOUND };
    struct Entry {
        uint64_t key;
        int depth;
        int value;
        Flag flag;
    };
    vector<Entry> table(TT_SIZE);

    uint64_t ZobristTable[GRIDSIZE][GRIDSIZE][2];
    uint64_t ZobristSide[2];
    uint64_t zobristHash = 0;

    void initZobrist() {
        mt19937_64 rng(chrono::steady_clock::now().time_since_epoch().count());
        for (int i = 0; i < GRIDSIZE; ++i)
            for (int j = 0; j < GRIDSIZE; ++j) {
                ZobristTable[i][j][0] = rng();
                ZobristTable[i][j][1] = rng();
            }
        ZobristSide[0] = rng();
        ZobristSide[1] = rng();
    }

    inline void updateHashAdd(int x, int y, int color) {
        int idx = (color == 1) ? 0 : 1;
        zobristHash ^= ZobristTable[x][y][idx];
    }

    inline void updateHashRemove(int x, int y, int color) {
        int idx = (color == 1) ? 0 : 1;
        zobristHash ^= ZobristTable[x][y][idx];
    }

    inline uint64_t getKey(int player) {
        int idx = (player == 1) ? 0 : 1;
        return zobristHash ^ ZobristSide[idx];
    }

    bool probe(uint64_t key, int depth, int alpha, int beta, int& value) {
        size_t idx = key % TT_SIZE;
        Entry& e = table[idx];
        if (e.key == key && e.depth >= depth) {
            if (e.flag == EXACT) {
                value = e.value;
                return true;
            }
            if (e.flag == LOWERBOUND && e.value >= beta) {
                value = e.value;
                return true;
            }
            if (e.flag == UPPERBOUND && e.value <= alpha) {
                value = e.value;
                return true;
            }
        }
        return false;
    }

    void store(uint64_t key, int depth, int value, Flag flag) {
        size_t idx = key % TT_SIZE;
        Entry& e = table[idx];
        if (e.key != key || depth >= e.depth) {
            e.key = key;
            e.depth = depth;
            e.value = value;
            e.flag = flag;
        }
    }
}

// =================== 预计算评分表（非lambda初始化） ===================
namespace PreCalc {
    constexpr double WINDOW_WEIGHT[10] = {
        70000,70000,350,315,140,
        65000,65000,210,105,7
    };

    // 普通函数初始化窗口评分表
    inline array<array<int, 7>, 7> buildWindowScoreTable() {
        array<array<int, 7>, 7> table{};
        for (int self = 0; self <= 6; ++self) {
            for (int opp = 0; opp <= 6; ++opp) {
                if (self > 0 && opp > 0) {
                    table[self][opp] = 0;
                }
                else if (self == 6) {
                    table[self][opp] = INF;
                }
                else if (self == 5) {
                    table[self][opp] = (int)WINDOW_WEIGHT[0];
                }
                else if (self == 4) {
                    table[self][opp] = (int)WINDOW_WEIGHT[1];
                }
                else if (self == 3) {
                    table[self][opp] = (int)WINDOW_WEIGHT[2];
                }
                else if (self == 2) {
                    table[self][opp] = (int)WINDOW_WEIGHT[3];
                }
                else if (self == 1) {
                    table[self][opp] = (int)WINDOW_WEIGHT[4];
                }
                else if (opp == 6) {
                    table[self][opp] = INF;
                }
                else if (opp == 5) {
                    table[self][opp] = (int)WINDOW_WEIGHT[5];
                }
                else if (opp == 4) {
                    table[self][opp] = (int)WINDOW_WEIGHT[6];
                }
                else if (opp == 3) {
                    table[self][opp] = (int)WINDOW_WEIGHT[7];
                }
                else if (opp == 2) {
                    table[self][opp] = (int)WINDOW_WEIGHT[8];
                }
                else if (opp == 1) {
                    table[self][opp] = (int)WINDOW_WEIGHT[9];
                }
                else {
                    table[self][opp] = 0;
                }
            }
        }
        return table;
    }

    constexpr array<array<int, 3>, 7> ROW_SCORE_TABLE = { {
        {0, 0, 0},          // 长度0
        {10, 200, 300},     // 长度1
        {100, 5100, 10000}, // 长度2
        {120, 3000, 6000},  // 长度3
        {200, 70000, 120000},// 长度4
        {100, 5000, 10000}, // 长度5
        {1000000, 1000000, 1000000} // 长度>=6
    } };
}

// =================== 工具函数 ===================
namespace ToolFuncs {
    inline bool inMap(int x, int y) {
        return x >= 0 && x < GRIDSIZE && y >= 0 && y < GRIDSIZE;
    }

    bool ProcStep(int x0, int y0, int x1, int y1, int color, bool check_only) {
        if (x1 == -1 || y1 == -1) {
            if (!inMap(x0, y0) || gridInfo[x0][y0] != grid_blank) return false;
            if (!check_only) {
                gridInfo[x0][y0] = color;
                TranspositionTable::updateHashAdd(x0, y0, color);
            }
            return true;
        }
        else {
            if (!inMap(x0, y0) || !inMap(x1, y1)) return false;
            if (gridInfo[x0][y0] != grid_blank || gridInfo[x1][y1] != grid_blank) return false;
            if (!check_only) {
                gridInfo[x0][y0] = color;
                TranspositionTable::updateHashAdd(x0, y0, color);
                gridInfo[x1][y1] = color;
                TranspositionTable::updateHashAdd(x1, y1, color);
            }
            return true;
        }
    }

    bool hasNeighbor(Point p, int radius) {
        int x = p.x, y = p.y;
        for (int dx = -radius; dx <= radius; dx++)
            for (int dy = -radius; dy <= radius; dy++) {
                int nx = x + dx, ny = y + dy;
                if (!inMap(nx, ny)) continue;
                if (gridInfo[nx][ny] != grid_blank) return true;
            }
        return false;
    }

    chrono::steady_clock::time_point startTime;

    bool TimeOut() {
        auto now = chrono::steady_clock::now();
        auto elapsed = chrono::duration_cast<chrono::milliseconds>(now - startTime).count();
        return elapsed >= OUT_TIME;
    }

    void SimulateStep(Point p, int Color) {
        gridInfo[p.x][p.y] = Color;
        TranspositionTable::updateHashAdd(p.x, p.y, Color);
    }

    void RollBackStep(Point p) {
        int oldColor = gridInfo[p.x][p.y];
        TranspositionTable::updateHashRemove(p.x, p.y, oldColor);
        gridInfo[p.x][p.y] = grid_blank;
    }

    // 使用静态初始化的窗口评分表（无lambda）
    int calcWindowScore(char window[6], int Color) {
        static const auto table = PreCalc::buildWindowScoreTable();
        int self = 0, opp = 0;
        for (int i = 0; i < 6; i++) {
            if (window[i] == Color) self++;
            else if (window[i] == -Color) opp++;
        }
        return table[self][opp];
    }

    int CalcRowScore(int len, int opens) {
        if (len >= 6) len = 6;
        if (opens < 0) opens = 0;
        else if (opens > 2) opens = 2;
        return PreCalc::ROW_SCORE_TABLE[len][opens];
    }

    bool IsWinning(int& x1, int& y1, int& x2, int& y2, int color) {
        for (int i = 0; i < GRIDSIZE; i++) {
            for (int j = 0; j < GRIDSIZE; j++) {
                for (const auto& d : DIR) {
                    int dx = d.first, dy = d.second;
                    vector<pair<int, int>> cells;
                    for (int k = 0; k < 6; k++) {
                        int nx = i + k * dx, ny = j + k * dy;
                        if (!inMap(nx, ny)) { cells.clear(); break; }
                        cells.push_back({ nx, ny });
                    }
                    if (cells.size() != 6) continue;
                    int self = 0, empty = 0;
                    vector<pair<int, int>> empties;
                    for (auto& c : cells) {
                        int v = gridInfo[c.first][c.second];
                        if (v == color) self++;
                        else if (v == grid_blank) { empty++; empties.push_back(c); }
                    }
                    if (self == 5 && empty == 1) {
                        x1 = empties[0].first; y1 = empties[0].second;
                        for (int a = 0; a < GRIDSIZE; a++)
                            for (int b = 0; b < GRIDSIZE; b++)
                                if (gridInfo[a][b] == grid_blank && !(a == x1 && b == y1)) {
                                    x2 = a; y2 = b; return true;
                                }
                        x2 = 0; y2 = 0; return true;
                    }
                    if (self == 4 && empty == 2) {
                        x1 = empties[0].first; y1 = empties[0].second;
                        x2 = empties[1].first; y2 = empties[1].second;
                        return true;
                    }
                }
            }
        }
        return false;
    }

    bool AlreadyWin(int color) {
        for (int i = 0; i < GRIDSIZE; i++) {
            for (int j = 0; j < GRIDSIZE; j++) {
                for (const auto& d : DIR) {
                    int dx = d.first, dy = d.second;
                    vector<pair<int, int>> cells;
                    for (int k = 0; k < 6; k++) {
                        int nx = i + k * dx, ny = j + k * dy;
                        if (!inMap(nx, ny)) { cells.clear(); break; }
                        cells.push_back({ nx, ny });
                    }
                    if (cells.size() != 6) continue;
                    int self = 0;
                    for (auto& c : cells) {
                        int v = gridInfo[c.first][c.second];
                        if (v == color) self++;
                    }
                    if (self == 6) return true;
                }
            }
        }
        return false;
    }

    bool IsDeadRow(int sx, int sy, int dx, int dy, int color, int len) {
        int total = len;
        int nx = sx + len * dx;
        int ny = sy + len * dy;
        while (inMap(nx, ny)) {
            if (gridInfo[nx][ny] == -color) break;
            total++;
            nx += dx;
            ny += dy;
        }
        int px = sx - dx;
        int py = sy - dy;
        while (inMap(px, py)) {
            if (gridInfo[px][py] == -color) break;
            total++;
            px -= dx;
            py -= dy;
        }
        return total < 6;
    }
}

// =================== 着法生成 ===================
namespace ChooseMove_Road {
    int EvaluatePoint(Point p, int Color) {
        int total = 0;
        int x = p.x, y = p.y;
        for (const auto& d : DIR) {
            int dx = d.first, dy = d.second;
            for (int offset = 0; offset < 6; offset++) {
                int sx = x - offset * dx;
                int sy = y - offset * dy;
                char window[6];
                bool valid = true;
                for (int k = 0; k < 6; k++) {
                    int nx = sx + k * dx;
                    int ny = sy + k * dy;
                    if (!ToolFuncs::inMap(nx, ny)) { valid = false; break; }
                    window[k] = gridInfo[nx][ny];
                }
                if (!valid) continue;
                total += ToolFuncs::calcWindowScore(window, Color);
            }
        }
        return total;
    }

    vector<Point> GetLegalPoints(int turnID, int Color) {
        vector<Point> pts;
        int radius = (turnID < 4) ? 3 : (turnID < 20 ? 2 : 2);
        for (int i = 0; i < GRIDSIZE; i++) {
            for (int j = 0; j < GRIDSIZE; j++) {
                Point p = { i, j, 0 };
                if (gridInfo[i][j] != grid_blank) continue;
                if (!ToolFuncs::hasNeighbor(p, radius)) continue;
                p.score = EvaluatePoint(p, Color);
                p.dist = abs(i - CENTER) + abs(j - CENTER);
                pts.push_back(p);
            }
        }
        if (pts.empty()) {
            for (int i = 0; i < GRIDSIZE; i++) {
                for (int j = 0; j < GRIDSIZE; j++) {
                    if (gridInfo[i][j] == grid_blank) {
                        Point p;
                        p.x = i, p.y = j, p.score = EvaluatePoint(p, Color);
                        p.dist = abs(i - CENTER) + abs(j - CENTER);
                        pts.push_back(p);
                    }
                }
            }
        }
        sort(pts.begin(), pts.end(), [](const Point& a, const Point& b) {
            if (a.score != b.score) return a.score > b.score;
            return a.dist < b.dist;
            });
        return pts;
    }
}

// =================== 全局形状评估 ===================
namespace EvaluateMethod_Shape {
    int OneGapArm(int x, int y, int dx, int dy, int color) {
        int stones = 0;
        bool used_gap = false;
        int nx = x + dx, ny = y + dy;
        while (ToolFuncs::inMap(nx, ny)) {
            int v = gridInfo[nx][ny];
            if (v == color) {
                ++stones;
                nx += dx; ny += dy;
                continue;
            }
            if (v == grid_blank && !used_gap) {
                int nx2 = nx + dx, ny2 = ny + dy;
                if (ToolFuncs::inMap(nx2, ny2) && gridInfo[nx2][ny2] == color) {
                    used_gap = true;
                    ++stones;
                    nx = nx2 + dx; ny = ny2 + dy;
                    continue;
                }
            }
            break;
        }
        return stones;
    }

    int JumpBonus(int player) {
        int bonus = 0;
        for (int x = 0; x < GRIDSIZE; x++) {
            for (int y = 0; y < GRIDSIZE; y++) {
                if (gridInfo[x][y] != player) continue;
                for (const auto& d : DIR) {
                    int jump_len = 1 + OneGapArm(x, y, d.first, d.second, player)
                        + OneGapArm(x, y, -d.first, -d.second, player);
                    if (jump_len >= 6)      bonus += 24000;
                    else if (jump_len == 5) bonus += 6000;
                    else if (jump_len == 4) bonus += 5000;
                }
            }
        }
        return bonus;
    }

    int EvaluateBoard(int player, bool is_oppo) {
        int totalScore = 0;
        for (int x = 0; x < GRIDSIZE; x++) {
            for (int y = 0; y < GRIDSIZE; y++) {
                if (gridInfo[x][y] != player) continue;
                for (const auto& d : DIR) {
                    int px = x - d.first, py = y - d.second;
                    if (ToolFuncs::inMap(px, py) && gridInfo[px][py] == player) continue;
                    int nx = x, ny = y, len = 0;
                    while (ToolFuncs::inMap(nx, ny) && gridInfo[nx][ny] == player) {
                        ++len; nx += d.first; ny += d.second;
                    }
                    int opens = 0;
                    if (ToolFuncs::inMap(nx, ny) && gridInfo[nx][ny] == grid_blank) ++opens;
                    if (ToolFuncs::inMap(px, py) && gridInfo[px][py] == grid_blank) ++opens;
                    int RowScore = ToolFuncs::CalcRowScore(len, opens);
                    if (ToolFuncs::IsDeadRow(x, y, d.first, d.second, player, len)) RowScore = 0;
                    if (opens == 0 && len < 6) RowScore = max(0, RowScore / 4);
                    totalScore += RowScore;
                }
            }
        }
        int result = totalScore + JumpBonus(player);
        return is_oppo ? static_cast<int>(result * 1.1) : result;
    }

    int EvaluateLeaf(int player) {
        if (ToolFuncs::AlreadyWin(player)) return INF;
        if (ToolFuncs::AlreadyWin(-player)) return -INF;
        return EvaluateBoard(player, false) - EvaluateBoard(-player, true);
    }
}

// =================== Alpha-Beta 搜索 ===================
namespace AlphaBeta_bySteps {
    int AlphaBetaNegamax(int depth, int width, int player, int alpha, int beta, int turnID) {
        if (ToolFuncs::TimeOut()) return 0;

        uint64_t key = TranspositionTable::getKey(player);
        int ttValue;
        if (TranspositionTable::probe(key, depth, alpha, beta, ttValue)) {
            return ttValue;
        }
        int alpha_orig = alpha;

        if (depth <= 0) {
            int val = EvaluateMethod_Shape::EvaluateLeaf(player);
            TranspositionTable::store(key, 0, val, TranspositionTable::EXACT);
            return val;
        }

        vector<Point> pts1 = ChooseMove_Road::GetLegalPoints(turnID, player);
        int width1 = min((int)pts1.size(), width);
        bool first_child = true;

        for (int i = 0; i < width1; i++) {
            Point p1 = pts1[i];
            if (gridInfo[p1.x][p1.y] != grid_blank) continue;
            ToolFuncs::SimulateStep(p1, player);

            vector<Point> pts2 = ChooseMove_Road::GetLegalPoints(turnID, player);
            int width2 = min((int)pts2.size(), width - 5);

            for (int j = 0; j < width2; j++) {
                Point p2 = pts2[j];
                if (gridInfo[p2.x][p2.y] != grid_blank) continue;
                ToolFuncs::SimulateStep(p2, player);

                int score;
                if (first_child) {
                    score = -AlphaBetaNegamax(depth - 1, width, -player, -beta, -alpha, turnID + 1);
                    first_child = false;
                }
                else {
                    score = -AlphaBetaNegamax(depth - 1, width, -player, -(alpha + 1), -alpha, turnID + 1);
                    if (score > alpha && score < beta) {
                        score = -AlphaBetaNegamax(depth - 1, width, -player, -beta, -alpha, turnID + 1);
                    }
                }

                ToolFuncs::RollBackStep(p2);

                if (score >= beta) {
                    ToolFuncs::RollBackStep(p1);
                    TranspositionTable::store(key, depth, beta, TranspositionTable::LOWERBOUND);
                    return beta;
                }
                if (score > alpha) {
                    alpha = score;
                    if (depth == DEPTH) {
                        BestMove.a = p1;
                        BestMove.b = p2;
                    }
                }
            }
            ToolFuncs::RollBackStep(p1);
        }

        TranspositionTable::Flag flag;
        if (alpha <= alpha_orig)       flag = TranspositionTable::UPPERBOUND;
        else if (alpha >= beta)        flag = TranspositionTable::LOWERBOUND;
        else                           flag = TranspositionTable::EXACT;
        TranspositionTable::store(key, depth, alpha, flag);
        return alpha;
    }
}

// =================== 主程序 ===================
int main() {
    srand((unsigned int)time(0));
    int x0, y0, x1, y1;
    int turnID;
    cin >> turnID;

    TranspositionTable::initZobrist();

    currBotColor = grid_white;
    for (int i = 0; i < turnID; i++) {
        cin >> x0 >> y0 >> x1 >> y1;
        if (x0 == -1) currBotColor = grid_black;
        if (x0 >= 0) ToolFuncs::ProcStep(x0, y0, x1, y1, -currBotColor, false);
        if (i < turnID - 1) {
            cin >> x0 >> y0 >> x1 >> y1;
            if (x0 >= 0) ToolFuncs::ProcStep(x0, y0, x1, y1, currBotColor, false);
        }
    }

    if (turnID == 1 && currBotColor == grid_black) {
        int cx = GRIDSIZE / 2, cy = GRIDSIZE / 2;
        cout << cx << " " << cy << " -1 -1" << endl;
        return 0;
    }

    int xA, yA, xB, yB;
    if (ToolFuncs::IsWinning(xA, yA, xB, yB, currBotColor)) {
        cout << xA << " " << yA << " " << xB << " " << yB << endl;
        return 0;
    }

    vector<Point> fallback = ChooseMove_Road::GetLegalPoints(turnID, currBotColor);
    BestMove.a = fallback[0];
    if (fallback.size() >= 2) {
        if (fallback[1].x == fallback[0].x && fallback[1].y == fallback[0].y)
            BestMove.b = fallback.size() > 2 ? fallback[2] : fallback[0];
        else
            BestMove.b = fallback[1];
    }
    else {
        BestMove.b = fallback[0];
    }

    ToolFuncs::startTime = chrono::steady_clock::now();
    AlphaBeta_bySteps::AlphaBetaNegamax(DEPTH, WIDTH, currBotColor, -INF, INF, turnID);

    cout << BestMove.a.x << " " << BestMove.a.y << " "
        << BestMove.b.x << " " << BestMove.b.y << endl;

    return 0;
}