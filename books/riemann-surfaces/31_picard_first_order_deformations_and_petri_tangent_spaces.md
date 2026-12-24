# 第三十一章　让线丛动一个无穷小量：Petri 乘法与特殊除子切空间

上一章研究了固定一个线丛及其截面零除子的无序变化。现在反过来，让线丛本身在 Picard 空间里变化，问它原有的截面能否一起跟着变。每个截面都满足跨坐标盘的粘接方程，把这条方程展开到一阶后会出现一个上同调障碍。利用 Serre 对偶，这些障碍就变成两类截面的普通乘法，从而得到特殊除子位置处 Brill–Noether 轨迹切空间的精确维数公式。

## 31.1　双数上的线丛与截面提升障碍

固定紧连通黎曼曲面 $X$，亏格 $g$；令 $L$ 为次数 $d$ 的全纯线丛。记 $h^i(L)=\dim_\mathbb C H^i(X,L)$。线丛在坐标开覆盖 $(U_i)_i$ 上由不消失的全纯转移函数 $g_{ij}$ 描述，并采用截面坐标 $s_i=g_{ij}s_j$ 的约定。一阶参数使用双数代数
$$
 \mathbb D=\mathbb C[\varepsilon]/(\varepsilon^2).
$$
在 $X$ 上把转移函数改为
$$
 g_{ij}^{(\varepsilon)}=g_{ij}(1+\varepsilon a_{ij}).
 \tag{31.1}
$$
三重交叠上，粘接条件恰变成 $a_{ij}+a_{jk}=a_{ik}$。若局部坐标乘以 $1+\varepsilon b_i$，$a_{ij}$ 改为 $a_{ij}+b_i-b_j$，因此一阶线丛变形分类为 $H^1(X,\mathcal O_X)$ 中的类 $\xi=[a]$。可以取足够细的 Stein 开覆盖或其细化来用 Čech 上同调计算这一群；这一步只依赖一阶线丛局部平凡。由此得到 $\operatorname{Pic}^d(X)$ 的切空间为 $H^1(X,\mathcal O_X)$，并且不依赖所选 $L$。它的维数是 $g$。

现在令 $s\in H^0(X,L)$，问 $s_i$ 能否改为 $\tilde s_i=s_i+\varepsilon u_i$，成为变形线丛上的截面。代入 (31.1) 得
$$
 u_i-g_{ij}u_j=a_{ij}s_i.
 \tag{31.2}
$$
右侧是 $L$ 值的 Čech 一阶闭链，改变 $a_{ij}$ 的代表只改变一个余边界。因此 $s$ 能提升当且仅当
$$
 \xi\cdot s=0\quad\text{在 }H^1(X,L)\text{ 中}.
 \tag{31.3}
$$
这里 $\cdot$ 表示由 $\mathcal O_X\otimes L\to L$ 诱导的乘法。若要求一个给定的有限维截面子空间整体提升，只要每个基向量满足 (31.3)，选择各自的提升并作 $\mathbb D$ 线性组合即可：它们模 $\varepsilon$ 的独立性确保所生成的子模为自由 $\mathbb D$ 模。故全部截面可同时提升的方向恰为线性映射
$$
 \Phi_L:H^1(X,\mathcal O_X)\longrightarrow
       \operatorname{Hom}(H^0(X,L),H^1(X,L)),\qquad
 \Phi_L(\xi)(s)=\xi\cdot s
 \tag{31.4}
$$
的核。

## 31.2　为何这个核是正确的 Brill–Noether 切空间

记特殊截面轨迹
$$
 W_d^r=\{[L]\in\operatorname{Pic}^d(X):h^0(L)\ge r+1\}.
$$
只凭集合定义不足以指定一个方案或解析子空间的一阶切空间。我们采用通常的行列式结构，其定义可以在双数上直接说明。选一个足够大的辅助有效**约化除子** $Z$，使 $\deg L(Z)>2g-2$。根据标准的曲线 Serre 对偶（$H^1(X,M)^\ast\simeq H^0(X,K\otimes M^{-1})$）和负次数线丛无非零全纯截面，$H^1(X,L(Z))=0$。设
$$
 E=H^0(X,L(Z)),\quad F=H^0(X,L(Z)|_Z),\qquad
 \psi:E\longrightarrow F .
$$
从限制短正合列 $0\to L\to L(Z)\to L(Z)|_Z\to0$ 得到
$$
 0\longrightarrow H^0(X,L)\longrightarrow E
 \xrightarrow{\psi}F\longrightarrow H^1(X,L)\longrightarrow0.
 \tag{31.5}
$$
在一阶变形线丛 $L_\varepsilon$ 上也可用同一个 $Z$。因为 $H^1(X,L(Z))=0$，序列 $0\to L(Z)\xrightarrow{\varepsilon}L_\varepsilon(Z)\to L(Z)\to0$ 在取全局截面后仍右端满射；选取 $E$ 的一组基的提升，便得到 $H^0(X,L_\varepsilon(Z))$ 的一组 $\mathbb D$ 基（模 $\varepsilon$ 的分量与乘 $\varepsilon$ 的分量分别由原基读出）。$Z$ 为有限个不同点，所以限制后的全局截面也为自由 $\mathbb D$ 模，其秩为 $\deg Z$。限制映射因此可写成矩阵 $\psi_\varepsilon$，化到 $\varepsilon=0$ 就是 $\psi$。

通常行列式结构对 $h^0\ge r+1$ 的条件采用秩界 $\operatorname{rank}\psi\le\dim E-r-1$，即该界加一阶的所有子式为零。在基变换下此条件保持；因此它告诉我们哪些双数方向属于这一切空间。下面在恰有 $r+1$ 个截面处证明它等价于 (31.4) 的核。

**引理 31.1（恰在秩界的双数矩阵）。** 若复矩阵 $\psi$ 秩为 $\rho$，$\psi_\varepsilon=\psi+\varepsilon B$ 是其一阶变分，则所有 $(\rho+1)$ 阶子式在 $\mathbb D$ 中为零当且仅当 $B$ 诱导的映射 $\ker\psi\to\operatorname{coker}\psi$ 为零。

**证明。** 在复源和复目标选基，把 $\psi$ 写成 $\operatorname{diag}(I_\rho,0)$。将 $B$ 相应分为四块。对任何一个右下角元素 $B_{ij}$，用左上角 $\rho$ 个行列连同该元素所在行列作子式，其值恰为 $\varepsilon B_{ij}$。因此必要性成立。反过来，可在 $\mathbb D$ 上用可逆行列操作消去左上块的 $\varepsilon$ 修正和两个非对角块，因为 $I_\rho+\varepsilon B_{11}$ 可逆，而 $\varepsilon^2=0$；剩余右下块就是 $\varepsilon B_{22}$。若为零，则全矩阵化为 $\operatorname{diag}(I_\rho,0)$，所有超秩子式为零。右下块恰表示题述核到余核的映射。$\square$

对任一 $s\in\ker\psi$，若 $\hat s=s+\varepsilon u$ 在 $E$ 的双数自由模中是提升，那么限制为零的条件是 $B s+\psi u=0$，可解恰当 $Bs$ 在余核中为零。这与 $s$ 提升成 $L_\varepsilon$ 的真正截面是同一个条件，故由 (31.2) 等价于 $\xi\cdot s=0$。当 $h^0(L)=r+1$，原矩阵恰在秩界上，应用引理得
$$
 T_{[L]}W_d^r=\ker\Phi_L .
 \tag{31.6}
$$
这里切空间始终指上述通常行列式结构的一阶切空间，不以实际可积的全纯曲线族来定义它。若 $h^0(L)>r+1$，矩阵的真实秩严格小于所要求的秩界，则每个相关子式的一阶项也为零（至少需要两个 $\varepsilon$ 因子才可能补足秩），所以该行列式结构的切空间为整个 Picard 切空间。此时 (31.6) 的核公式只适用于较严格的「让全部现有截面提升」条件，而不应误用于原来的秩界。

## 31.3　Serre 对偶把障碍化为 Petri 乘法

作为本节的标准外部输入，采用紧曲面上的解析 Serre 对偶：对于线丛 $M$，$H^1(X,M)$ 与 $H^0(X,K\otimes M^{-1})$ 有非退化复线性配对。该配对可以由 Dolbeault 代表 $\beta$ 与全纯微分截面 $\eta$ 的积分 $\int_X\eta\wedge\beta$ 表示；由于 $\eta$ 全纯，改变 $\beta$ 一个 $\bar\partial$ 边界，积分由 Stokes 定理保持不变。非退化性是 Serre 对偶的内容，不在此由 Stokes 单独推出。它与第十一章用留数得到的 Riemann–Roch 互补空间一致。这里使用配对的自然性：若 $\xi$ 由 $\mathcal O_X$ 值 $(0,1)$-形式 $\alpha$ 表示，则 $\xi\cdot s$ 由 $s\alpha$ 表示。于是
$$
 \langle \xi\cdot s,\eta\rangle_L
   =\int_X\eta\wedge s\alpha
   =\langle \xi,s\eta\rangle_{\mathcal O_X}.
 \tag{31.7}
$$
乘积 $s\eta$ 是全纯一形式。定义 Petri 映射
$$
 \mu_L:H^0(X,L)\otimes H^0(X,K\otimes L^{-1})
                  \longrightarrow H^0(X,K),\qquad
 s\otimes\eta\longmapsto s\eta .
$$

**定理 31.2（Petri 切空间公式）。** 若 $h^0(L)=r+1$，则
$$
 T_{[L]} W_d^r=(\operatorname{im}\mu_L)^\perp
 \subset H^1(X,\mathcal O_X),\qquad
 \dim T_{[L]}W_d^r=g-\operatorname{rank}\mu_L .
 \tag{31.8}
$$
正交指 Serre 对偶配对中的零化子，不是指定某个正定内积。

**证明。** 由 (31.6)，任一切方向须使每个 $\xi\cdot s$ 为零。Serre 对偶的非退化性说明这恰等价于 $\langle\xi\cdot s,\eta\rangle_L=0$ 对全部 $s,\eta$ 成立。由 (31.7) 即得到第一式。$H^1(X,\mathcal O_X)$ 与 $H^0(X,K)$ 完全对偶，零化子的维数正是 $g-\dim\operatorname{im}\mu_L$。$\square$

Riemann–Roch 给 $h^0(K\otimes L^{-1})=g-d+r$。若 Petri 映射单射，切维数为
$$
 \rho(g,r,d)=g-(r+1)(g-d+r).
 \tag{31.9}
$$
若不单射，则切维数为 $\rho+\dim\ker\mu_L$，这条等式甚至在 $\rho<0$ 的特殊曲线上也成立（非负性限制了可能发生的核）。不能仅由此推出局部实际维数等于切维数，也不能推出一般曲线上 Petri 必单射；这些是更深的 Brill–Noether 与 Gieseker–Petri 问题。可对照 [Landesman, Geometry of Algebraic Curves 讲义](https://people.math.harvard.edu/~landesman/assets/math-282-harvard-algebraic-curves-notes.pdf#page=85)，这里证明的范围是给定线丛处的切空间公式。

## 31.4　无基点二元笔束上的精确算例

若 $L$ 只有两条独立截面且无基点，则 $r=1$，第二十九章的笔束技巧应用到剩余线丛 $K\otimes L^{-1}$，给
$$
 \ker\mu_L\simeq H^0(X,K\otimes L^{-2}),\qquad
 \dim T_{[L]}W_d^1
   =2d-g-2+h^0(K\otimes L^{-2}).
 \tag{31.10}
$$
例如亏格 $g\ge3$ 的超椭圆曲面，取二重覆盖的纤维线丛 $L=\mathcal O(F)$。由第二十八章，$K=(g-1)F$，$h^0(L)=2$ 且 $h^0(K\otimes L^{-2})=h^0((g-3)F)=g-2$。因此在 $d=2$ 时切维数为零。这意味着任何保持两条截面的线丛一阶变形都平凡，而不只是「存在一个二重覆盖」。这里低次数完全线性系的维数来自具体超椭圆基，不能用一般曲线上的期望数替代。

## 习题

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 取 $L=\mathcal O_X$。直接用截面粘接方程说明常数截面 $1$ 能随一阶变形提升当且仅当 $\xi=0$，进而求 $T_{[\mathcal O_X]}W_0^0$。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 若 $L$ 的次数为 $d$ 且 $h^0(L)=1$，证明 $\mu_L$ 单射，并求 $W_d^0$ 在 $[L]$ 处的切维数。为何无需假定其有效除子是单点无重的？

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 设 $X$ 非超椭圆且亏格五，$L$ 为无基点次数三笔束，$h^0(L)=2$。利用切维数非负证明 $K\otimes L^{-2}$ 至少有一个非零截面，再证明它至多有一维截面，求 $W_3^1$ 在此处的切维数。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 设 $g=4,d=3$，$L$ 是无基点完整笔束。分别在 $K\simeq L^{\otimes2}$ 与不成立时，求 $W_3^1$ 的切维数。切维数一能否直接证明实际存在一参数族的此类线丛？

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 在 $g\ge3$ 的超椭圆曲面上令 $L=\mathcal O(F)$ 为二重覆盖纤维线丛。比较 $W_2^0$ 与 $W_2^1$ 在 $[L]$ 的行列式切空间，解释两者为什么不必相同，并指出前者的切维数是否等于其集合维数。

</div>
