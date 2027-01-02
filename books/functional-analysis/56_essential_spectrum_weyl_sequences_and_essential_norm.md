# 第五十六章　紧扰动抹去多少谱，哪些部分绝不会消失

Fredholm 本质谱由模紧算子商代数中的不可逆性确定，反映在任意紧扰动下保持不变的谱信息。本章针对有界自伴算子证明本质谱的 Weyl 序列判据及谱投影判据，刻画普通谱与本质谱的差集，并计算对角算子、非原子测度空间上的乘法算子的本质谱与本质范数。

## 56.1 Fredholm 本质谱

设 $H$ 为无限维复 Hilbert 空间，$A\in\mathcal B(H)$ 为有界算子，定义 Fredholm 本质谱
$$
 \sigma_{\mathrm{ess}}(A)
  =\{\lambda\in\mathbb C:A-\lambda I \text{ 不是 Fredholm 算子}\}.
$$
由上一章 Atkinson 定理，该集合等于商代数 $\mathcal Q(H)$ 中 $[A]$ 的谱。由于 $H$ 无限维，$I$ 不紧，故该商代数为非零含幺复 Banach 代数；由复 Banach 代数的谱非空紧性（见第六十章引理 60.1 及其前的谱界论证），本质谱为非空紧集。若 $A-\lambda I$ 可逆，则它为 Fredholm，故 $\sigma_{\mathrm{ess}}(A)\subseteq\sigma(A)$。对于任意紧算子 $K$，
$$
 \sigma_{\mathrm{ess}}(A+K)=\sigma_{\mathrm{ess}}(A).
$$
由商类相等可得，也可由上一章的紧扰动稳定性分别对 $K$ 与 $-K$ 的应用得到。

注意：对于一般非自伴算子，存在若干不同的本质谱定义，例如另一些定义还要求 Fredholm 指数为零。本章采用上述 Fredholm 本质谱定义，在讨论 Weyl 序列时限定为自伴算子。

## 56.2 谱投影的无限维性与 Weyl 序列

下面设 $A=A^*$。其谱测度记为 $E$（见第十九章），因此对任意 $x\in H$，
$$
 \|(A-\lambda I)x\|^2
 =\int_{\sigma(A)}|t-\lambda|^2\,d\langle E(t)x,x\rangle .
$$
对 $\lambda\in\mathbb R$，记开区间 $I_\epsilon=(\lambda-\epsilon,\lambda+\epsilon)$。称 $(x_j)$ 为本质谱意义的 Weyl 序列（也称奇异序列），若
$$
 \|x_j\|=1,\qquad x_j\rightharpoonup0,\qquad
 \|(A-\lambda I)x_j\|\longrightarrow0.
$$
与一般近似特征向量相比，弱收敛为零的附加条件排除了在固定有限维子空间中反复取用近似特征向量的情形。

**定理 56.1（有界自伴算子的 Weyl 本质谱判据）。** 对 $\lambda\in\mathbb R$，下列条件等价：

1. $\lambda\in\sigma_{\mathrm{ess}}(A)$；
2. 对每个 $\epsilon>0$，谱投影 $E(I_\epsilon)$ 都有无限维值域；
3. 存在本质谱意义的 Weyl 序列；
4. 存在一组标准正交向量 $x_j$，使 $\|(A-\lambda I)x_j\|\to0$。

**证明。** 若存在 $\epsilon>0$ 使谱投影 $P=E(I_\epsilon)$ 有限秩，则在相应的不变正交补 $(I-P)H$ 上，谱演算给 $(A-\lambda I)$ 的有界逆，其范数不超过 $1/\epsilon$。具体地，取有界 Borel 函数 $f(t)=1/(t-\lambda)$（在区间外）与 $f(t)=0$（在区间内）定义 $S=f(A)$，满足
$$
 S(A-\lambda I)=(A-\lambda I)S=I-P.
$$
由 Atkinson 判别可知 $A-\lambda I$ Fredholm。因此条件 1 蕴含条件 2。

若条件 2 成立，可逐步选单位向量 $x_j\in E(I_{1/j})H$，使其正交于此前所选的全部向量。因为对应谱子空间无限维，故每一步均可完成此选择。谱演算给 $\|(A-\lambda I)x_j\|\le1/j$，故条件 4 成立。标准正交向量列弱收敛为零（由 Bessel 不等式），于是条件 4 蕴含条件 3。

最后，若 $A-\lambda I$ Fredholm，则其近似逆 $S$ 满足 $S(A-\lambda I)=I+K$，其中 $K$ 紧。设条件 3 中的单位向量列 $(x_j)$ 弱收敛于零。若 $\|Kx_j\|\not\to0$，则存在 $c>0$ 及子列 $(x_{j_k})$，使 $\|Kx_{j_k}\|\ge c$。由紧性再取一子列，使其像在范数下收敛；而由有界线性算子的弱连续性，该子列的像仍弱收敛于零，其范数极限必为零，矛盾。故 $\|Kx_j\|\to0$。另一方面 $S(A-\lambda I)x_j\to0$，由 $x_j=S(A-\lambda I)x_j-Kx_j$ 知 $\|x_j\|\to0$，与单位范数条件矛盾。因此条件 3 蕴含条件 1，从而四个条件等价。

自伴算子的谱为实数，其本质谱也包含于实轴。若 $\lambda\in\sigma(A)\setminus\sigma_{\mathrm{ess}}(A)$，存在 $\epsilon>0$ 使谱投影 $P=E((\lambda-\epsilon,\lambda+\epsilon))$ 有限秩。在 $(I-P)H$ 上，谱测度的支撑与 $\lambda$ 的距离至少为 $\epsilon$，故该限制算子的谱不与 $(\lambda-\epsilon,\lambda+\epsilon)$ 相交；整个算子的谱为两个限制算子的谱之并，故 $\lambda$ 是有限维限制算子的谱点，具有有限重数，并可选更小邻域使其不含其他谱点。反过来，若 $\lambda$ 是有限重的孤立特征值，则某足够小谱邻域的投影等于 $E(\{\lambda\})$，其值域为 $\ker(A-\lambda I)$（由谱积分公式），故有限秩，因而 $\lambda$ 不在本质谱中。

所以
$$
 \sigma(A)\setminus\sigma_{\mathrm{ess}}(A)
 =\{\text{有限重的孤立特征值}\}.
$$
该刻画要求同时具备孤立性与有限重性。某个有限重特征值如果也是其余谱点的聚点，就仍属于本质谱。

## 56.3 两类可直接读出的本质谱

**命题 56.2（有界实对角算子的本质谱）。** 设 $Ae_n=a_ne_n$ 作用于 $\ell^2(\mathbb N)$ 的标准正交基，$a_n$ 为有界实数列。则
$$
 \sigma_{\mathrm{ess}}(A)
 =\bigcap_{N\ge1}\overline{\{a_n:n\ge N\}}.
$$
右端是全部子列极限（包括无限次重复出现的值）。

**证明。** 谱投影 $E((\lambda-\epsilon,\lambda+\epsilon))$ 的像正是由满足 $|a_n-\lambda|<\epsilon$ 的基向量所张成的闭子空间。故其为无限维的充要条件是相应指标集无限。该条件对每个 $\epsilon>0$ 成立，等价于每个尾部子集的闭包都包含 $\lambda$。使用定理 56.1 即得公式。

例如若 $a_1=7$，之后的偶数项为 $1/n$，奇数项为 $1+1/n$，则尾部聚点为 $0,1$。额外有限个或孤立有限重谱点虽出现在完整谱中，却没有出现在该本质谱中。

**命题 56.3（非原子区间上的乘法算子）。** 在 $L^2(0,1)$ 上设 $M_f u=fu$，其中 $f\in L^\infty(0,1)$ 为实值函数。定义其实值本质值域为
$$
 \operatorname{essran}(f)
 =\{\lambda\in\mathbb R:
       |\{x:|f(x)-\lambda|<\epsilon\}|>0
             \ \text{对每个 }\epsilon>0\}.
$$
则 $\sigma_{\mathrm{ess}}(M_f)=\operatorname{essran}(f)$，并且完整谱也等于该集合。

**证明。** 乘法算子的谱投影是以指标函数 $\mathbf1_{\{|f-\lambda|<\epsilon\}}$ 乘法。若集合的测度为零，该投影就是零；若该集合具有正测度，由 Lebesgue 测度的非原子性，可将其分解为无穷多个成对不交、各具正测度的子集，归一化这些子集的指标函数即构成一组正交单位向量。所以投影值域无限维。由定理 56.1 得本质谱刻画。若 $\lambda$ 不属于本质值域，存在 $\epsilon>0$ 使几乎处处 $|f-\lambda|\ge\epsilon$，于是乘法算子 $M_{1/(f-\lambda)}$ 有界且为逆，这说明该 $\lambda$ 不属于完整谱。再结合本质谱包含于完整谱及自伴谱的实值性，便得到第二个等号。

非原子性保证任意正测度集合所支撑的平方可积函数空间为无限维。含原子的测度空间则可能出现有限维谱子空间。在离散计数测度情形，乘法算子可识别为对角算子，并适用尾部判据。

## 56.4 本质范数衡量全部紧扰动也无法去除的大小

定义任意有界算子 $A$ 的本质范数
$$
 \|A\|_{\mathrm{ess}}
       =\inf_{K\in\mathcal K(H)}\|A-K\|.
$$
它就是 $[A]$ 在商代数中的范数。若 $A$ 紧，则本质范数为零；反之由紧算子集合的算子范数闭性可得本质范数为零蕴含 $A$ 紧。

**定理 56.4（自伴算子的本质范数公式）。** 若 $A=A^*$，则
$$
 \|A\|_{\mathrm{ess}}=\max_{\lambda\in\sigma_{\mathrm{ess}}(A)}|\lambda|.
$$

**证明。** 记右端为 $M$。对每个本质谱点 $\lambda$，由定理 56.1 取相应 Weyl 序列。对任意紧 $K$ 有 $Kx_j\to0$，而 $Ax_j-\lambda x_j\to0$。于是
$$
 \lim_{j\to\infty}\|(A-K)x_j\|=|\lambda|,\qquad
 \|A-K\|\ge|\lambda|.
$$
对任意本质谱点、任意紧算子成立，故 $\|A\|_{\mathrm{ess}}\ge M$。

反过来取 $\epsilon>0$，考虑谱的紧子集
$$
 F=\sigma(A)\cap\{t:|t|\ge M+\epsilon\}.
$$
其中不含本质谱点。因此对每个 $t\in F$ 都有一个开谱邻域的投影为有限秩。由紧性存在有限个此类开邻域覆盖 $F$，这些谱投影值域的线性张成空间为有限维，且包含 $E(F)H$（谱测度可加正交的性质给有限并的投影值域包含于这些值域的和）。从而 $E(F)$ 有限秩。令 $K=A E(F)$，则 $K$ 也有限秩；在余下谱点上 $|t|<M+\epsilon$，由谱演算得
$$
 \|A-K\|=\|A(I-E(F))\|\le M+\epsilon.
$$
令 $\epsilon\downarrow0$ 即得所需上界，与下界合并完成证明。

对命题 56.2 的对角算子，$\|A\|_{\mathrm{ess}}=\limsup_{n\to\infty}|a_n|$，因为有界实数列的子列极限构成本质谱，且其绝对值可沿取到上极限的子列趋近该上极限。对命题 56.3 的实乘法算子，由本质值域的定义知 $\max_{\lambda\in\operatorname{essran}(f)}|\lambda|=\|f\|_{L^\infty}$：若某值超过本质上界，则它不属于本质值域；反之取任意 $0<c<\|f\|_{L^\infty}$，集合 $\{|f|>c\}$ 具有正测度，至少有一侧实区间 $[c,\|f\|_{L^\infty}]$ 或 $[-\|f\|_{L^\infty},-c]$ 上的原像具正测度，该区间必含某本质值（否则由紧性取有限个零测度原像的邻域覆盖即矛盾）。令 $c$ 趋向本质上界，得等号；本质上界为零时结论显然。因此乘法算子的本质范数等于 $\|f\|_{L^\infty}$。

进一步阅读：Richard Melrose 的 [Hilbert 空间算子理论讲义](https://math.mit.edu/~rbm/18-102-S18/Chapter3.pdf) 中关于自伴谱演算、紧和 Fredholm 算子的章节。本章以强谱投影和模紧逆建立本质谱判据，因而没有调用针对一般非正规算子的其他本质谱约定。

## 习题

<div data-mb-exercise="ch56-ex01">

**56.1　普通谱与本质谱的区别。** 在 $\ell^2(\mathbb N)$ 上令 $a_1=5$，对 $n\ge2$ 令 $a_n=1$（$n$ 偶）或 $a_n=1/n$（$n$ 奇）。求实对角算子 $A$ 的普通谱、本质谱与本质范数，并判定 $0$、$1$ 和 $5$ 是否是有限重的孤立特征值。

</div>

<div data-mb-exercise="ch56-ex02">

**56.2　直接构造 Weyl 序列。** 对 $L^2(0,1)$ 上的乘法算子 $M_x$，求本质谱。再直接构造对应于谱点 $\lambda=0$ 的一组正交单位向量，使 $\|M_xu_j\|_2\to0$，不通过已有的乘法算子结论。

</div>

<div data-mb-exercise="ch56-ex03">

**56.3　孤立点也可能属于本质谱。** 令 $A$ 为到无穷维闭子空间 $M$ 的正交投影，且 $M^\perp$ 恰好一维。求普通谱、本质谱、各谱点的重数与本质范数。

</div>

<div data-mb-exercise="ch56-ex04">

**56.4　某些非自伴算子不适用本章的单侧序列判据。** 采用上一章的等距嵌入 $Je_n=e_{2n}$。证明 $0\in\sigma_{\mathrm{ess}}(J)$，但不存在单位向量列使 $\|Jx_j\|\to0$。解释与定理 56.1 无冲突的原因。

</div>

<div data-mb-exercise="ch56-ex05">

**56.5　最优的紧修正可以怎样选。** 设 $a_n=2+1/n$，$A$ 为相应实对角算子。求 $\|A\|$、$\|A\|_{\mathrm{ess}}$；构造一个非零紧算子 $K$ 使 $\|A-K\|=\|A\|_{\mathrm{ess}}$。判断该下确界在有限秩算子范围内是否可达。

</div>

[本章习题解答](SOLUTIONS.md#第五十六章)
