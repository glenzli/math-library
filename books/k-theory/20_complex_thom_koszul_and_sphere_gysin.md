# 第二十章　复向量丛的 Koszul Thom 类与球面丛

线丛的 Thom 类在圆周上只要一个逆评价映射。秩一以上，沿同一向量评价会留下很大的核，不能原样照搬。本章把外幂排成一个复形：每个非零向量给出显式收缩，使这个复形在零截面之外没有同调。从边界忘掉这个收缩，剩下的是整系数的外幂交替和；用它乘一次，就能计算球面丛中出现的自由方向和挠元。

## 20.1　所有外幂组成一个相对类

全章用有限 CW 复形 $X$ 上的复拓扑 K 理论，并采用[第十六章](16_projective_space_and_integral_k_ring.md)的外积、长正合列与二周期性。设 $E\to X$ 为正秩 $r$ 的复向量丛，选一个 Hermitian 度量，记 $D(E)$、$S(E)$ 为单位圆盘丛、单位球面丛，$p$ 为投影。内积约定在第一个变量上线性，所以对 $v\in E_x$，$\alpha_v(w)=\langle w,v\rangle$ 是线性余向量。

在 $p^*\bigwedge^\bullet E^\vee$ 的 $(x,v)$ 处取微分 $\iota_v$，即以 $v$ 作内乘。对余向量分解出来的外积，它是逐项配对并按位置取交替符号的运算；做两遍时每一对位置正负相消，故 $\iota_v^2=0$。记 $\varepsilon(\alpha_v)$ 为左外乘 $\alpha_v$，由内乘的有符号 Leibniz 规则，
$$
\iota_v\varepsilon(\alpha_v)+\varepsilon(\alpha_v)\iota_v
=\|v\|^2 I.
\tag{20.1}
$$
只要 $v\ne0$，除以 $\|v\|^2$ 得到一个链收缩，故复形在零截面之外正合。将偶、奇次丛分别直和，得到自伴的奇算子 $c(v)=\iota_v+\varepsilon(\alpha_v)$，平方是 $\|v\|^2I$。这里的自伴性可在一组正交基上核对：删去一个因子与补回同一个因子的矩阵互为伴随。边界上 $c(v)$ 从偶部到奇部是同构，故定义相对类
$$
u_E=
[\,p^*\textstyle\bigwedge^{\mathrm{ev}}E^\vee,\
   p^*\textstyle\bigwedge^{\mathrm{odd}}E^\vee,\
   c(v)|_{\mathrm{ev}}\,]\in K^0(D(E),S(E)).
\tag{20.2}
$$
该相对三元组可以像[第十七章](17_line_thom_classes_and_lens_space_k_theory.md)那样在边界沿同构粘合，并减去沿恒等粘合的奇部丛。对线丛，在单位向量 $v$ 处 $c(v)$ 的偶到奇方向把 1 送到 $\alpha_v$，它是逆评价所得的余向量；这使本章符号与第十七章的 $u_L$ 一致。更换 Hermitian 度量时，用径向缩放认同各圆盘与球面，再沿两度量的凸组合取同伦，可知相对类不变。

**命题 20.1（直和与零截面）。** 在同一底上的两丛，借直和圆盘对与纤维乘积圆盘对的识别，有
$$
u_{E\oplus F}=u_E u_F .
\tag{20.3}
$$
忘掉 $u_E$ 的边界数据，再拉回到零截面，得到
$$
e_K(E)=\lambda_{-1}(E^\vee)=
\sum_{j=0}^r (-1)^j[\textstyle\bigwedge^jE^\vee]\in K^0(X).
\tag{20.4}
$$

**证明。** 这里使用相对外积的标准复形描述：两个在各自边界上正合的有界丛复形取带分次符号的张量积，总复形在乘积对的边界上仍正合，并代表两个相对类的外积。奇偶折叠后，边界同构由微分加其伴随给出。这个描述与 (20.2) 一起可对照 [Atiyah–Bott–Shapiro，《Clifford Modules》§10–12](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bottk.pdf) 以及 [Atiyah–Singer 的复形模型](https://math.uchicago.edu/~shmuel/tom-readings/ASI.pdf)。在本例中可直接核对：$\bigwedge^\bullet(E\oplus F)^\vee$ 按分次等于两份外幂的张量积；在 $E$ 的 $k$ 次因子上，内乘微分为 $\iota_v\otimes I+(-1)^k I\otimes\iota_w$。若 $\epsilon_E$ 按偶奇作用为 $+1,-1$，其加伴随的算子就是 $c(v)\otimes I+\epsilon_E\otimes c(w)$。两项反交换，故平方为 $(\|v\|^2+\|w\|^2)I$，只要任一因子在边界上就可逆。逐纤维将积圆盘的最大值范数径向换成直和的欧氏范数，向量只乘正标量，从而不改相对类。这给出 (20.3)，即在底空间对角线上拉回外积。忘掉同构只剩偶部减奇部；沿零截面，$p^*E^\vee$ 变回 $E^\vee$，得到 (20.4)。

特别地，若 $E$ 真正分成线丛的直和，则 $e_K(E)=\prod_j(1-[L_j^\vee])$。如果含平凡线丛作为直和项，乘积为零；但这个结论并不把一个虚丛的形式拆分误作实际的直和分解。

## 20.2　Thom 同构需要哪一条周期性

**定理 20.2（复向量丛的 Thom 同构）。** 对 $i=0,1$，映射
$$
K^i(X)\longrightarrow K^i(D(E),S(E)),\qquad
a\longmapsto p^*a\,u_E
\tag{20.5}
$$
为同构。

**证明。** 在一个纤维 $\mathbb C^r$ 中取正交单位基。由 (20.3)，限制类是 $r$ 份二维球面的生成元的外积，因此在 $S^{2r}$ 上是 Bott 周期性生成元（由第十七章归一，可能带整体符号）。只用普通球面的 Bott 乘积定理作为输入，不将一般丛的 Thom 同构作为输入。

现在按有限 CW 的骨架过滤 $X$。在一个 $n$ 胞腔的特征盘上 $E$ 平凡，Thom 空间的新层把胞腔边界和纤维球面都压掉，得到
$$
(D^n\times D^{2r})/
\bigl((\partial D^n\times D^{2r})\cup(D^n\times S^{2r-1})\bigr)
\simeq S^n\wedge S^{2r}.
$$
同一层的各胞腔给这些空间的有限楔和。原底空间过滤中的相对胞腔是 $S^n$；(20.5) 的相对版本逐胞腔就是与刚确认的球面生成元作外积，所以在两种奇偶次上都是同构。它与限制、连接映射相容：拉回自然，并且所乘的 Thom 类来自当前层的偶次相对群。具体地，相对底对 $(X^{(n)},X^{(n-1)})$ 的乘积还在旧层的圆盘上为零，因此正落入相应的 Thom 空间对。比较两条相邻层长正合列，旧层的同构和新层的相对同构由五引理给新层同构。从空层归纳得到 (20.5)。

## 20.3　球面丛留下乘法的核和余核

令 $q:S(E)\to X$ 为投影。圆盘丛收缩到零截面；取圆盘对的长正合列，借 (20.5) 识别其中的相对群。由 (20.4)，忘掉相对数据的箭头现在就是乘 $e=e_K(E)$，因此得到
$$
K^i(X)\xrightarrow{\cdot e}K^i(X)\xrightarrow{q^*}K^i(S(E))
\xrightarrow{\partial_E}K^{i+1}(X)\xrightarrow{\cdot e}K^{i+1}(X).
\tag{20.6}
$$
指标以 2 为周期。这给出 $K^i(S(E))$ 的短正合列：左端是 $K^i(X)$ 中乘 $e$ 的余核，右端是 $K^{i+1}(X)$ 中乘 $e$ 的核。未给定额外条件时不能直接把两端当成一个指定直和。若 $K^1(X)=0$，偶次群只剩余核，而且由环同态 $q^*$ 得到环同构；奇次群由连接映射与零次群中的核同构：
$$
K^0(S(E))\simeq K^0(X)/(e),\qquad
K^1(S(E))\simeq\{a\in K^0(X):ea=0\}.
\tag{20.7}
$$

**例题 20.3。** 在 $X=\mathbf{CP}^2$ 上设 $\gamma$ 为重言线丛，$x=1-[\gamma]$，$E=\gamma\oplus\gamma^{\otimes2}$。写 $R=\mathbb Z[x]/(x^3)$。乘以单位 $(1-x)^3$ 后，$e$ 变成
$$
\bigl((1-x)-1\bigr)\bigl((1-x)^2-1\bigr)=2x^2
\quad\text{在 }R\text{ 中}.
$$
乘单位不会改变理想或乘法的核。于是 $K^0(S(E))$ 是 $\mathbb Z[x]/(x^3,2x^2)$，而 $K^1(S(E))$ 由连接映射识别为 $\mathbb Zx\oplus\mathbb Zx^2$。例如 $x^2$ 在 $K^0$ 中确实是二阶挠元：理想 $(2x^2)$ 只含 $x^2$ 的偶数倍，不能把它简写成 $(x^2)$。

## 习题

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 在 $E_x=\mathbb C^2$ 取 $v=(a,b)$ 及标准正交基。以 $(1,e_1^\vee\wedge e_2^\vee)$ 和 $(e_1^\vee,e_2^\vee)$ 为偶、奇基，写出 $c(v)$ 从偶到奇的矩阵，核对它的伴随与边界可逆性。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 设 $E$ 是 $\mathbf{CP}^m$ 上秩 $r\ge1$ 的平凡复丛。求 $K^0(S(E))$ 的环及 $K^1(S(E))$ 的加法群，并区分两者用到的正合列箭头。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 在 $\mathbf{CP}^2$ 上取 $E=\gamma\oplus\gamma$。计算 $K^0(S(E))$ 和 $K^1(S(E))$，指出零次环的关系和连接映射识别的实际核。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 在 $\mathbf{CP}^3$ 上取 $E=\gamma^{\otimes2}\oplus\gamma^{\otimes3}$。求偶次群的整数不变因子以及奇次群；说明为什么不能只看两个对角系数。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 取底空间 $S^1$ 上的平凡复线丛。只用 (20.6) 与球面 K 群求 $S(E)$ 的两个 K 群，解释为什么这个例子不能照搬 (20.7)。

</div>

[查看本章完整题解](SOLUTIONS.md#第二十章)
