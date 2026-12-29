# #h-0c7f333f426ca2e2 Cantor 条带的盒维数

习题 #h-b8874723f4ba9e76（把 Cantor 集沿竖直方向拉开）：设 $A\subset\mathbb R^d$、$B\subset\mathbb R^m$ 均非空有界。证明对每个 $r>0$ 都有 $M_r(A\times B)=M_r(A)M_r(B)$。若 $B$ 的盒维数存在且为 $b$，求 $A\times B$ 的上下盒维数与 $A$ 的上下盒维数之间的关系。用这一关系计算 $C\times[0,1]$ 的盒维数，其中 $C$ 是例 4.6 的 Cantor 集。

解答 #h-930319a7322818a6（对应 @h-b8874723f4ba9e76）：由定义 4.2，$\mathbb R^{d+m}$ 中的边长 $r$ 的网格立方体恰是 $\mathbb R^d$ 和 $\mathbb R^m$ 中相同边长的网格立方体的乘积。这样的乘积碰到 $A\times B$，当且仅当两个因子分别碰到 $A$ 和 $B$。所有占用格子因此一一对应于两个占用格号集合的笛卡尔积，故 $M_r(A\times B)=M_r(A)M_r(B)$。

取对数，再除以 $\log(1/r)$，乘积的比值就成为两个因子的比值之和。若 $\dim_{\mathrm B}B=b$，由命题 4.3，$B$ 的网格比值趋于 $b$。给定 $\eta>0$，在充分小的尺度上，乘积的比值介于 $A$ 的比值加 $b-\eta$ 和加 $b+\eta$ 之间。分别取上下极限，再令 $\eta\downarrow0$，由命题 4.3 得
$$
\underline{\dim}_{\mathrm B}(A\times B)=\underline{\dim}_{\mathrm B}A+b,
\qquad
\overline{\dim}_{\mathrm B}(A\times B)=\overline{\dim}_{\mathrm B}A+b.
$$

例 4.5 的单坐标计数给出 $M_r([0,1])=\lfloor1/r\rfloor+1$，在 $0<r\le1$ 时介于 $r^{-1}$ 和 $2r^{-1}$ 之间。命题 4.4 因而给出 $\dim_{\mathrm B}[0,1]=1$。再用例 4.6，得到
$$
\dim_{\mathrm B}(C\times[0,1])=1+\frac{\log2}{\log3}.
$$
