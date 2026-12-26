# 第九十七章　低维悬挂怎样将绕数和 Bott 类放进不含幺代数

一维直线和二维平面的连续函数若要求在无穷远处消失，就不再组成含幺代数；它们的单位化却分别对应于圆周和球面上的连续函数。此前圆周的酉绕数与球面的投影绕数，因而可以通过去掉无穷远处的标量部分，转化为非含幺代数的两份 K 群。本章明确写出这个转化、在直线上的绕数生成元和在平面上的 Bott 投影差，并强调这些基准例子是低维悬挂计算，而不是未经证明的对任意系数代数的完整 Bott 周期性。

## 97.1　从一点紧化到单位化

对非紧局部紧 Hausdorff 空间 $X$，记 $X^+=X\cup\{\infty\}$ 为其一点紧化，规定 $\infty$ 的邻域为紧集的补集连同 $\infty$。在本章只使用 $X=\mathbb R$ 或 $\mathbb R^2$ 及它们的紧度量一点紧化。$C_0(X)$ 是在无穷远处消失的连续复函数，最小单位化自然为
$$
C_0(X)^+\cong C(X^+).
$$

**命题 97.1（紧化点的标量核）。** 在上述识别中，标量商就是在 $\infty$ 处取值的映射 $\epsilon:C(X^+)\to\mathbb C$。因而对 $i=0,1$，
$$
K_i(C_0(X))=\ker\bigl(K_i(C(X^+))\xrightarrow{\epsilon_*}K_i(\mathbb C)\bigr).
$$
并有直和分解 $K_i(C(X^+))\cong K_i(C_0(X))\oplus K_i(\mathbb C)$。

**证明。** 任取 $f\in C_0(X)$、$\lambda\in\mathbb C$，函数 $f+\lambda$ 延拓至 $\infty$ 取值为 $\lambda$，由消失条件恰好连续。反过来任意 $g\in C(X^+)$，$g|_X-g(\infty)$ 在无穷远消失，因此这样的延拓构成一一对应星同构。标量商就是 $\epsilon$。按非含幺 K 群的单位化定义，得到所述核。常数函数的含幺星同态 $j:\mathbb C\to C(X^+)$ 满足 $\epsilon j=\operatorname{id}$，故诱导群同态也有 $\epsilon_*j_*=\operatorname{id}$。任取 $x$，写
$$
x=\bigl(x-j_*\epsilon_*x\bigr)+j_*\epsilon_*x,
$$
第一项在核中，第二项属于常数类的像，交集为零。因此得到该直和分解。这一结论只是分裂群的代数计算，不依赖非分裂扩张的一般正合性。

## 97.2　直线的一点紧化与绕数生成元

由 Cayley 变换
$$
z(t)=\frac{t-i}{t+i},\qquad t\in\mathbb R,
$$
直线同胚于单位圆去掉 $1$ 的部分，且当 $|t|\to\infty$ 时 $z(t)\to1$。这给一点紧化 $\mathbb R^+\cong\mathbb T$，将 $\infty$ 送到 $1$。因此
$$
K_0(C_0(\mathbb R))=\ker(K_0(C(\mathbb T))\to K_0(\mathbb C)),\qquad
K_1(C_0(\mathbb R))=\ker(K_1(C(\mathbb T))\to K_1(\mathbb C)).
$$
[第二十七章](27_six_term_k_theory_and_toeplitz_defect_index.md)已经计算 $K_0(C(\mathbb T))=\mathbb Z[1]$、$K_1(C(\mathbb T))\cong\mathbb Z$（以行列式绕数为坐标）。取值映射把单位类送到秩一单位类，故第零 K 群上的映射为同构。而 $K_1(\mathbb C)=0$，第一 K 群上标量商映射恒零。因此
$$
K_0(C_0(\mathbb R))=0,\qquad K_1(C_0(\mathbb R))\cong\mathbb Z.
$$

具体生成元正是上面的 $z(t)$，由于 $z(t)-1=-2i/(t+i)\to0$，它是单位化中的酉元且标量部分为 $1$。当 $t$ 从 $-\infty$ 走向 $+\infty$ 时，令 $t=-\cot(\theta/2)$，$0<\theta<2\pi$，就得到 $z(t)=e^{i\theta}$。因此该生成元的绕数为正一。其逆酉元 $z(t)^*$ 的绕数为负一。这明确了低维悬挂计算的符号约定，而不仅仅说第一 K 群抽象同构于整数群。

## 97.3　平面紧化与秩零 Bott 差

二维平面的一点紧化为 $S^2$。将平面坐标写作 $w=x+iy$，取投影到球面的公式
$$
(s_1,s_2,s_3)
=\left(\frac{2x}{1+|w|^2},
\frac{2y}{1+|w|^2},\frac{|w|^2-1}{1+|w|^2}\right).
$$
它是从平面到球面去掉北极 $(0,0,1)$ 的同胚，$|w|\to\infty$ 时趋于北极。结合第九十五章与第九十六章的结论，
$$
K_0(C(S^2))\cong\mathbb Z\oplus\mathbb Z,\qquad
K_1(C(S^2))=0,
$$
其中第零 K 群坐标为恒定秩和赤道粘接绕数。取在北极的值时，连续投影变成一个复有限维投影，类就是秩，所以 $\epsilon_*:(r,k)\mapsto r$。故
$$
K_0(C_0(\mathbb R^2))\cong\{0\}\oplus\mathbb Z,\qquad
K_1(C_0(\mathbb R^2))=0.
$$

将第九十五章的 Bott 投影代入上述球面坐标，得到平面上的公式
$$
P(w)=\frac1{1+|w|^2}
\begin{pmatrix}
|w|^2&\bar w\\
w&1
\end{pmatrix}.
$$
它为秩一投影，且 $|w|\to\infty$ 时趋于
$$
P_\infty=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
因此 $P-P_\infty\in M_2(C_0(\mathbb R^2))$，形式差
$$
\beta_2=[P]-[P_\infty]\in K_0(C_0(\mathbb R^2))
$$
在紧化球面的坐标下正是 $(0,1)$，给出所选定向的整数生成元。不能把 $P$ 单独当成 $C_0(\mathbb R^2)$ 中的投影，因为它在无穷远保持一个非零常投影；只有形式差才属于标量核。

**命题 97.2（无穷远消失的投影为何不能表示非零类）。** 对 $X=\mathbb R$ 或 $\mathbb R^2$，任何 $p\in M_n(C_0(X))$ 的投影必为零。

**证明。** $p$ 作为连续矩阵函数的秩在连通空间 $X$ 上恒定；由于矩阵元素在无穷远消失，矩阵范数也在那里趋向零。于是存在某点使 $\|p(x)\|<1$，而非零有限维投影的范数为一，所以 $p(x)=0$，常秩必须为零。故 $p$ 处处为零。

因此对二维平面，虽 $K_0(C_0(\mathbb R^2))$ 非零，但无法由非含幺代数本身的单个非零投影表示其生成元。单位化后两个投影的差在这里不是多余的技术步骤，而是必要的结构。

## 97.4　悬挂的语言与计算范围

对于任意 $C^*$ 代数 $B$，常将 $SB=C_0(\mathbb R)\otimes_{\min}B$ 称为悬挂（亦可用开区间与直线的同胚定义）。在最小张量积下，
$$
C_0(\mathbb R)\otimes_{\min}C_0(\mathbb R)\cong C_0(\mathbb R^2).
$$
确实以空间变量分别乘函数的方式，简单张量送到乘积函数 $f(x)g(y)$。通过分别用 $C_0(\mathbb R)$ 在直和 Hilbert 空间上逐点评价的忠实表示，可见最小张量积中的有限和范数就是其在 $\mathbb R^2$ 的上确界。乘积函数有限和组成自伴代数，分离点并在每一点有不消失的函数，且所有这些函数在无穷远消失；由局部紧空间的 Stone–Weierstrass 定理，它们一致稠密于 $C_0(\mathbb R^2)$。于是完成同构。

因此上面的直线和二维平面分别为 $S\mathbb C$ 与 $S^2\mathbb C$（此处上标表示两次悬挂，不是球面本身）。对于复数系数我们已得到两次计算：
$$
\begin{aligned}
(K_0(S\mathbb C),K_1(S\mathbb C))&=(0,\mathbb Z),\\
(K_0(S^2\mathbb C),K_1(S^2\mathbb C))&=(\mathbb Z,0).
\end{aligned}
$$
第二行和 $(K_0(\mathbb C),K_1(\mathbb C))$ 具有一样的群，并给出具体 Bott 差这一生成元。这正是一般复 Bott 周期性的低维基准。但要对任意 $B$ 证明 $K_i(S^2B)\cong K_i(B)$，还必须构造自然的 Bott 映射并论证其逆；本章的标量计算没有代替那个更强的定理。

## 习题

[查看本章题解](SOLUTIONS.md#第九十七章)

<div data-mb-exercise="ch97-ex01">

**练习 97.1（直线绕数的符号）。** 验证 $z(t)=(t-i)/(t+i)$ 在 $t=-\cot(\theta/2)$ 时恰为 $e^{i\theta}$，证明 $z(t)^k$ 对应第一 K 群中的整数 $k$，包括负整数。

</div>

<div data-mb-exercise="ch97-ex02">

**练习 97.2（平面 Bott 差的衰减）。** 将球面 Bott 公式换成平面坐标 $w$，得到 $P(w)$。计算 $P(w)-P_\infty$ 的各矩阵元素，并证明它们都在无穷远消失。

</div>

<div data-mb-exercise="ch97-ex03">

**练习 97.3（共轭后的 Bott 生成元）。** 将平面公式 $P(w)$ 的 $w$ 与 $\bar w$ 对换，得 $P_-(w)$。用赤道过渡框架的绕数判断 $[P_-]-[P_\infty]$ 在 $K_0(C_0(\mathbb R^2))$ 中的取值。

</div>

<div data-mb-exercise="ch97-ex04">

**练习 97.4（标量商的分裂）。** 对 $X=\mathbb R^2$，写出常数包含使 $\epsilon$ 分裂的具体映射，并在 $K_0(C(S^2))\cong\mathbb Z^2$ 坐标下说明任意 $(r,k)$ 如何分解为常数类与平面 Bott 差的整数倍。

</div>

<div data-mb-exercise="ch97-ex05">

**练习 97.5（非含幺 K 群的投影障碍）。** 假设想把 $\beta_2=[P]-[P_\infty]$ 表示为某个 $M_n(C_0(\mathbb R^2))$ 的投影类。为什么这是不可能的？说明此结论是否和 $\beta_2\ne0$ 矛盾。

</div>
