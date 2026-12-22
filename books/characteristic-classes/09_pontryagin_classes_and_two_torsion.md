# 第九章　实向量丛复化以后，哪些陈类还能看见

一条没有定向的实直线绕一圈，有可能把方向翻过来。把它允许乘复数后，翻转只像一个相位变化，却不等于这条丛已经平凡。对一般实丛也是如此：复化后有些整数陈类可能是二挠元，曲率形式看不见它们；另外一些偶编号陈类则能在实系数中留下信息。Pontryagin 类挑出后一组，同时保留原来的整数定义。本章要区分：哪些公式在整数上严格成立，哪些只能在去掉二挠元以后使用。

底空间仍为紧光滑流形 $B$。未注明的类均为整系数。设 $E$ 是实秩 $r$ 向量丛，复化 $E_{\mathbb C}=E\otimes_{\mathbb R}\mathbb C$ 的复秩仍是 $r$。定义
$$
p_j(E)=(-1)^j c_{2j}(E_{\mathbb C})\in H^{4j}(B;\mathbb Z),
\qquad p(E)=1+p_1(E)+p_2(E)+\cdots .
\tag{9.1}
$$
若 $2j>r$，该分量按陈类的秩条件为零。这个定义无需给 $E$ 定向。拉回和复化交换，陈类对拉回自然，故 Pontryagin 类也是自然的；加平凡实丛不改变它，因为复化后的平凡丛总陈类等于 $1$。

## 9.1 奇编号的陈类未必零，但二倍必须是零

**命题 9.1（共轭符号及其后果）。** 对复丛 $F$，$c_i(\bar F)=(-1)^i c_i(F)$。若 $F=E_{\mathbb C}$ 来自实丛，则对每个奇数 $i$ 有 $2c_i(E_{\mathbb C})=0$。

**证明。** 共轭线丛与对偶线丛同构（第五章的 Hermitian 内积给出），且由式 (7.2)，$c_1(\bar L)=-c_1(L)$。在第七章旗丛上把任意 $F$ 拉成线丛直和，则共轭后的陈根逐个变号；第 $i$ 个初等对称多项式每项含恰好 $i$ 个根，故得到所述符号。由整系数旗丛拉回单射，等式在原底空间成立。复化丛还有一个复线性同构 $E_{\mathbb C}\to\overline{E_{\mathbb C}}$，在同一个底层实丛上写为 $e\otimes z\mapsto e\otimes\bar z$，目标的复乘法已经反转。于是奇数 $i$ 时 $c_i=-c_i$，所以 $2c_i=0$，未推出 $c_i=0$ 本身。

**定理 9.2（直和公式及其整数误差）。** 对任意实丛 $E,G$，$p(E\oplus G)-p(E)p(G)$ 的每一齐次分量均被 $2$ 杀掉。因此
$$
p(E\oplus G)=p(E)p(G)
\quad\text{在 }H^*(B;\mathbb Z[1/2])\text{，特别在有理或实系数中成立。}
\tag{9.2}
$$
若任一丛复化后的所有奇编号陈类在整数上已为零，则式 (9.2) 在整数上也成立。

**证明。** 复化与直和交换。第七章 Whitney 公式给
$$
(-1)^j c_{2j}(E_{\mathbb C}\oplus G_{\mathbb C})
 =(-1)^j\sum_{a+b=2j}c_a(E_{\mathbb C})\,c_b(G_{\mathbb C}).
$$
两下标都为偶数的项正好是 $p(E)p(G)$ 的 $4j$ 次分量，因为 $(-1)^{a/2}(-1)^{b/2}=(-1)^j$。剩余的两下标都为奇数，每项由命题 9.1 被 $2$ 杀掉；若一个丛的所有奇项为零，就没有剩余。将系数映到 $2$ 可逆的环后，所有这些误差也为零。

**例题 9.3（整数 Whitney 乘积确实可能失败）。** 设 $\gamma\to\mathbb{RP}^4$ 为重言实线丛，$L=\gamma_{\mathbb C}$，$x=c_1(L)$。证明 $x^2$ 是非零的二挠元，从而 $p(\gamma\oplus\gamma)\ne p(\gamma)^2$。

**解。** 实线上的内积使 $\gamma\otimes_{\mathbb R}\gamma$ 平凡，故 $L^{\otimes2}$ 平凡，$2x=0$。使用《代数拓扑》第八章的模二射影空间环 $H^*(\mathbb{RP}^4;\mathbb F_2)=\mathbb F_2[t]/(t^5)$，其中 $t$ 为一次生成元。要知道 $x$ 的模二像，只需证明它非零。限制到前三个实坐标的 $\mathbb{RP}^2$，复线丛 $L^*$ 有截面，由复线性泛函 $z_0+iz_1$ 逐点限制到对应的复直线给出。此截面唯一的零点是 $[0:0:1]$；在该点的实仿射坐标 $(u,v)$ 中，选标架 $(u,v,1)$，截面系数是 $u+iv$，零点非退化。第七章的 Thom 类计算取模二后可对非定向底空间使用：局部度只计奇偶，零点切除说明模二基本类上配对为 $1$。所以 $c_1(L^*)=-x$ 的模二像为 $t^2$，$x^2$ 的模二像为 $t^4\ne0$。由 $2x=0$，$2x^2=0$。另一方面 $p(\gamma)=1$（秩一），而 $(\gamma\oplus\gamma)_{\mathbb C}=L\oplus L$ 的 $c_2=x^2$。故 $p_1(\gamma\oplus\gamma)=-x^2\ne0$，正是定理 9.2 允许的误差。

## 9.2 欧拉类的平方，以及曲率的迹

**定理 9.4（偶秩最高 Pontryagin 类）。** 若 $E$ 是定向实秩 $2m$ 丛，则
$$
p_m(E)=e(E)^2.
\tag{9.3}
$$
特别地，若 $E$ 是复线丛 $L$ 的底层实丛并取复定向，则 $p_1(E)=c_1(L)^2$。

**证明。** $E_{\mathbb C}$ 的底层实丛可写为 $E\oplus E$，以实部、虚部为两项。若 $(e_1,\ldots,e_{2m})$ 是一组正向实纤维基，那么这一直和基先列完 $e_i$，再列完 $ie_i$；而复定向的正向实基依次交错列出 $e_1,ie_1,e_2,ie_2,\ldots$。两者之差是 $(2m)(2m-1)/2$ 次交换的符号，即 $(-1)^m$。由第七章定理 7.4，$c_{2m}(E_{\mathbb C})$ 是其底层实丛按复定向的欧拉类；按直和定向则由式 (7.1) 是 $e(E)e(E)$。结合定向变号给 $c_{2m}(E_{\mathbb C})=(-1)^m e(E)^2$，代入定义即得。线丛结论再用 $e(L_{\mathbb R})=c_1(L)$。

**命题 9.5（第一曲率式）。** 给实丛 $E$ 取欧氏度量和相容联络，记其在正交标架下的曲率矩阵二形式为 $\Omega$。第一 Pontryagin 类的实系数像由闭形式
$$
-\frac1{8\pi^2}\operatorname{tr}(\Omega\wedge\Omega)
\tag{9.4}
$$
表示。

**证明。** 欧氏联络复化为 $E_{\mathbb C}$ 的酉联络，曲率仍由同一实斜对称矩阵 $\Omega$ 表示。用第八章的归一化 $\Theta=i\Omega/(2\pi)$，有 $\operatorname{tr}\Theta=0$。行列式 $\det(I+z\Theta)$ 的二次项系数为 $\frac12((\operatorname{tr}\Theta)^2-\operatorname{tr}(\Theta^2))$，可由二阶主子式求和核对，矩阵乘法中的标量二形式因偶次而交换。代入 $\Theta$ 得该系数为 $\operatorname{tr}(\Omega\wedge\Omega)/(8\pi^2)$。由定理 8.2 它闭且代表 $c_2(E_{\mathbb C})$ 的实像；式 (9.1) 前面的负号给出式 (9.4)。这项计算不能恢复例题 9.3 的挠类。

**例题 9.6（复射影空间的实切丛）。** 求复射影空间实切丛的总 Pontryagin 类。

**解。** 令 $H$ 是 $\mathbb{CP}^q$ 上的超平面线丛，$h=c_1(H)$。第八章例题 8.3 的切空间叙述在任意 $q$ 都给出 $T\mathbb{CP}^q\oplus\mathbb C\cong H^{\oplus(q+1)}$ 作为复丛：把 $\operatorname{Hom}(S,\mathbb C^{q+1})$ 投到 $\operatorname{Hom}(S,\mathbb C^{q+1}/S)$，核是由恒等映射标记的 $\operatorname{Hom}(S,S)$，再取 Hermitian 补分裂。对底层实丛，$(H_{\mathbb R})_{\mathbb C}\cong H\oplus\bar H$：将复结构 $J$ 复线性延拓，取其 $+i,-i$ 两个特征丛。它的总陈类为 $(1+h)(1-h)=1-h^2$，所以此处可在整数上直接乘，得到
$$
p\bigl(T_{\mathbb R}\mathbb{CP}^q\bigr)=(1+h^2)^{q+1}.
\tag{9.5}
$$
例如 $q=2$ 时 $p_1=3h^2$，在复定向的基本类上积分为 $3$。这一步利用 $h^2$ 在顶维评价为 $1$，不是把第一陈数直接当成 Pontryagin 数。

关于 Pontryagin 类的整数性质，可对照 Milnor 与 Stasheff 的 [Characteristic Classes](https://press.princeton.edu/books/paperback/9780691081229/characteristic-classes) 第十五章。特别注意一般直和公式的系数限制。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 写出任意两个实丛的 $p_1(E\oplus G)$ 与 $p_1(E),p_1(G)$ 的整数差项。对例题 9.3 的 $\gamma$，分别算 $p_1(\gamma\oplus\gamma)$ 和 $p_1(\gamma\oplus\mathbb R)$。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 在 $\mathbb{CP}^2\times\mathbb{CP}^2$ 上，$a,b$ 为两因子的超平面类。取两条复线丛 $L_+,L_-$，第一陈类为 $a+b,a-b$。对实丛 $E=(L_+)_{\mathbb R}\oplus(L_-)_{\mathbb R}$，计算 $e(E),p_1(E),p_2(E)$，核对最高 Pontryagin 类公式。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 用式 (9.5) 计算 $T_{\mathbb R}\mathbb{CP}^4$ 的 $p_1,p_2$，并分别求 $p_1^2$ 和 $p_2$ 在复定向基本类上的求值。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 令 $E$ 为定向实秩六丛。在实部、虚部直和与复定向的比较中，写出具体的符号，求 $c_6(E_{\mathbb C})$ 和 $p_3(E)$。若反转 $E$ 的定向，哪些类改变？

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 若某正交标架下曲率分成两个 $2\times2$ 块 $\begin{pmatrix}0&-\omega_j\\\omega_j&0\end{pmatrix}$，$j=1,2$，其中 $\omega_j$ 为实二形式，直接算式 (9.4)。若这种块分解来自两条定向实平面丛的直和，解释结果与它们的欧拉类有何关系。

</div>
