# 第八十四章　有限覆盖映射怎样产生带纤维内积的对应模

一个空间到自身的可逆变换只需关注每个点的唯一原像，但对于有限多对一的连续映射，每个点都有一小簇原像。若想把这种动力过程编码进算子代数，不能直接用变换的逆定义自同构，却可以把函数的右乘位置改到映射后的点，并把同一纤维上的内积相加。这将产生一份并不对称的函数对应模。本章证明覆盖的局部平凡结构恰能提供有限框架，并将模的高次张量识别为覆盖映射的迭代。

## 84.1　覆盖上的左右作用与纤维内积

设 $X$ 为非空紧度量空间，$\sigma:X\to X$ 为 $d$ 层覆盖，$d\ge1$。这里假设 $\sigma$ 连续满射，每个点有恰好 $d$ 个原像，并且每个 $y$ 都有开邻域 $U$，其原像 $\sigma^{-1}(U)$ 分成 $d$ 个互不相交的开片，每片被 $\sigma$ 同胚地送到 $U$。取 $\mathcal A=C(X)$，定义选择的右模空间 $E=C(X)$，右作用和内积为
$$
(\xi a)(x)=\xi(x)a(\sigma(x)),\qquad
\langle\xi,\eta\rangle(y)=\sum_{\sigma(x)=y}\overline{\xi(x)}\eta(x).
$$
左作用仍在原位置逐点乘：$\varphi(a)\xi(x)=a(x)\xi(x)$。

**定理 84.1（有限覆盖对应模）。** 这些公式定义从 $\mathcal A$ 到自身的对应模，且左作用 $\varphi$ 忠实。

**证明。** 在任何覆盖平凡邻域 $U$ 定义 $d$ 个连续逆支 $s_i:U\to X$，内积在 $U$ 上为 $\sum_{i=1}^d\overline{\xi(s_i(y))}\eta(s_i(y))$，因此连续。右模作用显然保持连续性，且
$$
\langle\xi,\eta a\rangle(y)
=\sum_{\sigma(x)=y}\overline{\xi(x)}\eta(x)a(y)
=\langle\xi,\eta\rangle(y)a(y).
$$
对称性、复线性及非负自内积都由有限和得出；若 $\langle\xi,\xi\rangle=0$，则任取 $x$ 并令 $y=\sigma(x)$，该纤维的非负和为零，故 $|\xi(x)|^2=0$。于是内积正定。

模范数满足
$$
\|\xi\|_\infty\le\|\xi\|_E
=\sup_{y\in X}\left(\sum_{\sigma(x)=y}|\xi(x)|^2\right)^{1/2}
\le\sqrt d\,\|\xi\|_\infty.
$$
因此由 $C(X)$ 的一致范数完备性，得到模范数完备性。左作用与右作用交换，且有界，范数不超过 $\|a\|_\infty$；逐点计算得到 $\varphi(a)^*=\varphi(\bar a)$。因而是含幺星同态。若 $\varphi(a)=0$，在常函数 $1$ 上测试给出 $a=0$，故忠实。

注意这个对应模的右乘使用 $\sigma(x)$ 而左乘使用 $x$，因此它一般不是标准乘法对应模。覆盖纤维的多个点则共同参加同一个代数值内积。

## 84.2　局部逆支怎样生成有限框架

**定理 84.2（覆盖分支的有限 Parseval 框架）。** 上述 $E$ 具有有限 Parseval 框架，因而代数有限生成。

**证明。** 由紧性，选覆盖平凡邻域的有限开覆盖 $(U_\alpha)_\alpha$，并取连续的非负单位分解权重 $\chi_\alpha$，满足 $\sum_\alpha\chi_\alpha=1$ 且 $\operatorname{supp}\chi_\alpha\subset U_\alpha$。后者可由紧度量空间有限开覆盖的连续单位分解定理得到；具体地，先取较小开覆盖 $V_\alpha$ 使 $\overline V_\alpha\subset U_\alpha$，再利用到补集的距离构造非负函数在 $V_\alpha$ 上正、支集包含于 $U_\alpha$，最后除以这些函数的正总和。

写 $\sigma^{-1}(U_\alpha)=\coprod_{j=1}^d W_{\alpha,j}$，每个 $W_{\alpha,j}$ 对应一个逆支。定义
$$
\eta_{\alpha,j}(x)=
\begin{cases}
\sqrt{\chi_\alpha(\sigma(x))},&x\in W_{\alpha,j},\\
0,&x\notin W_{\alpha,j}.
\end{cases}
$$
它连续：在 $\sigma^{-1}(U_\alpha)$ 内，每片相对开闭，片内外公式均连续；在其外部的边界，由 $\operatorname{supp}\chi_\alpha\subset U_\alpha$，权重在基空间边界附近为零，所以延零连接连续。

任取 $\xi\in E$、$x\in X$，记 $y=\sigma(x)$。计算
$$
\bigl(\eta_{\alpha,j}\langle\eta_{\alpha,j},\xi\rangle\bigr)(x)
=\eta_{\alpha,j}(x)\sum_{\sigma(x')=y}
\overline{\eta_{\alpha,j}(x')}\xi(x').
$$
若 $y\notin U_\alpha$ 或权重为零，这一项为零；若 $\chi_\alpha(y)>0$，只有包含 $x$ 的唯一片 $j$ 会贡献，且该片在同一纤维中只有一个点 $x$，故贡献值为 $\chi_\alpha(y)\xi(x)$。对所有 $\alpha,j$ 求和，得到 $\xi(x)$。于是 $\sum_{\alpha,j}\theta_{\eta_{\alpha,j},\eta_{\alpha,j}}=1_E$。命题 74.2 给出代数有限生成。

局部逆支未必能拼成全局逆支，因此使用单位分解的有限框架一般比寻找一个全局正交基更自然。不同邻域的支集可重叠，这些框架向量也不要求彼此正交。

## 84.3　张量幂和动力迭代

记 $E_n$ 为将 $\sigma$ 换成 $\sigma^n$ 所得的对应模，$\sigma^0=\operatorname{id}$，故 $E_0=\mathcal A$ 的标准模。迭代 $\sigma^n$ 是 $d^n$ 层覆盖：将局部覆盖平凡邻域缩小，使其每个逆支像都落在下一次覆盖的平凡邻域，即可逐次组成有限逆支；每一层纤维有 $d$ 个点，所以 $n$ 次纤维有 $d^n$ 个点。定理 84.1 对每个 $E_n$ 适用。

**定理 84.3（迭代就是内张量）。** 对非负整数 $n,m$，有对应模酉同构
$$
E_n\otimes_{\mathcal A} E_m\cong E_{n+m},
\qquad
\xi\otimes\eta\longmapsto\bigl(x\mapsto\xi(x)\eta(\sigma^n(x))\bigr).
$$

**证明。** 写此映射为 $W$. 平衡关系左侧的 $(\xi a)\otimes\eta$ 在 $x$ 处映为 $\xi(x)a(\sigma^n(x))\eta(\sigma^n(x))$，右侧的 $\xi\otimes\varphi_m(a)\eta$ 映为同一表达式，因为 $\varphi_m$ 是逐点左乘。右作用相容性来自 $\sigma^m\circ\sigma^n=\sigma^{n+m}$，左作用相容性是逐点相乘。

核对两纯张量的内积。对 $y\in X$，
$$
\begin{aligned}
\langle W(\xi\otimes\eta),W(\xi'\otimes\eta')\rangle(y)
&=\sum_{\sigma^{n+m}(x)=y}\overline{\xi(x)}\xi'(x)
\overline{\eta(\sigma^n(x))}\eta'(\sigma^n(x))\\
&=\sum_{\sigma^m(u)=y}\overline{\eta(u)}
\left(\sum_{\sigma^n(x)=u}\overline{\xi(x)}\xi'(x)\right)\eta'(u)\\
&=\langle\eta,\varphi_m(\langle\xi,\xi'\rangle)\eta'\rangle(y).
\end{aligned}
$$
这正是内张量积内积；有限和因此保持半内积，零范数商后延拓为内积保持映射。任给 $f\in E_{n+m}=C(X)$，取 $\xi=f\in E_n$、$\eta=1\in E_m$，就有 $W(\xi\otimes\eta)=f$，故满射。由此成为酉对应模同构。特别地，$E^{\otimes n}\cong E_n$。

## 84.4　圆周幂映射的全局正交框架

取 $X=\mathbb T$，$\sigma(z)=z^d$。这是 $d$ 层覆盖。此时可以不借助多个邻域，而显式给出框架
$$
\eta_k(z)=d^{-1/2}z^k,\qquad k=0,\ldots,d-1.
$$
固定 $y\in\mathbb T$，选任意 $x_0$ 使 $x_0^d=y$，纤维为 $x_j=x_0\omega^j$，$j=0,\ldots,d-1$，其中 $\omega=e^{2\pi i/d}$。于是
$$
\langle\eta_k,\eta_\ell\rangle(y)
=d^{-1}x_0^{\ell-k}\sum_{j=0}^{d-1}\omega^{j(\ell-k)}
=\delta_{k\ell}.
$$
此外在同一纤维内，$\sum_{k=0}^{d-1}\eta_k(x)\overline{\eta_k(x')}=1$ 当 $x=x'$，否则为零，因为 $x/x'$ 是非平凡的 $d$ 次单位根。这给出每个 $\xi$ 的框架重建式。于是此覆盖对应模与 $\mathcal A^d$ 右 Hilbert 模酉同构，但其左作用经此同构后不是所有代数元素都只简单地逐坐标相乘。迭代映射 $z\mapsto z^{d^n}$ 同理得到 $d^n$ 元正交框架。

## 习题

[查看本章题解](SOLUTIONS.md#第八十四章)

<div data-mb-exercise="ch84-ex01">

**练习 84.1（可逆变换是单层覆盖）。** 若 $d=1$，证明 $\sigma$ 是同胚。求 $\langle\xi,\eta\rangle$ 的公式，证明 $\{1\}$ 是有限框架，并将 $E$ 与标准右模通过一个酉映射识别。

</div>

<div data-mb-exercise="ch84-ex02">

**练习 84.2（双覆盖的纤维函数）。** 令 $\sigma(z)=z^2$ 于圆周。对 $\xi(z)=1+z$ 计算 $\langle\xi,\xi\rangle(y)$，以及 $\|\xi\|_E$，并与一致范数比较。

</div>

<div data-mb-exercise="ch84-ex03">

**练习 84.3（覆盖重复两次）。** 对一般 $d$ 层覆盖，取 $\xi=\eta=1\in E$。计算 $\langle\xi,\xi\rangle$、$\langle\xi\otimes\eta,\xi\otimes\eta\rangle$ 及其两份模向量范数。

</div>

<div data-mb-exercise="ch84-ex04">

**练习 84.4（局部框架的内积迹和）。** 对定理 84.2 构造的局部框架，证明 $\sum_{\alpha,j}\langle\eta_{\alpha,j},\eta_{\alpha,j}\rangle=d\cdot1$。该等式是否要求局部框架正交？

</div>

<div data-mb-exercise="ch84-ex05">

**练习 84.5（圆周坐标的左作用矩阵）。** 取 84.4 节的框架 $(\eta_k)$，计算 $\varphi(z)\eta_k$ 在该框架下的坐标，其中 $z$ 表示圆周坐标函数，并证明这张矩阵为酉。

</div>
