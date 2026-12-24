# 第三十九章　小 Hamilton 变换为何至少有这么多不动点，它们的辛指标怎样从 Hessian 读出

若一个环面 Hamilton 变换足够接近恒等，可以用上一章的中点闭一形式表示，而且 Hamilton 终点条件恰使它为全局正合。此时不动点问题便降成一个普通光滑函数的临界点问题。我们将精确推导非退化不动点与 Morse 临界点的对应，用环面的 Betti 数给出下界，并从这张图的缩放同位上直接计算 Conley–Zehnder 指标及局部不动点符号。

## 39.1 不动点是生成函数的临界点

仍在 $T^{2n}$ 上，设 $\phi$ 用[第 38 章的中点图](38_torus_midpoint_generating_forms_and_flux.md)表示

$$
x=m-w(m)/2,\qquad y=m+w(m)/2,\qquad
\|w\|_\infty<1,\quad\|Dw\|_\infty<2.
$$

假定 $\phi$ 为 Hamilton 终点。由 (38.6) 存在全局光滑实函数 $F$，使 $\omega_0(w,\cdot)=dF$。在环面上不动点条件为 $y=x$ 模 $\mathbb Z^{2n}$，即 $w(m)$ 为一个整数向量。因为其 Euclidean 长度严格小于一，整数向量只能为零。因此

$$
\boxed{\operatorname{Fix}(\phi)=\{m:w(m)=0\}
=\{m:dF(m)=0\}.}
\tag{39.1}
$$

这里中点和初始点使用相同环面坐标：在 $w=0$ 时确有 $x=m=y$，所以等式不是仅保证同数量的两个集合，而是给出这张图中的逐点对应。

在任一对应点 $m_0$，令 $W=Dw(m_0)$。对 (38.1) 求导得到

$$
D\phi(m_0)=(I+W/2)(I-W/2)^{-1},\qquad
D\phi(m_0)-I=W(I-W/2)^{-1}.
\tag{39.2}
$$

因 $\|W\|<2$，第二式中的逆合法。Hessian 双线性型为

$$
H(v,z)=\operatorname{Hess}_{m_0}F(v,z)
=\omega_0(Wv,z).
\tag{39.3}
$$

由于 $\omega_0$ 非退化，$H$ 的核恰为 $W$ 的核。结合 (39.2)，不动点非退化（即 $D\phi-I$ 可逆）当且仅当 $F$ 的对应临界点为 Morse 临界点。

## 39.2 Morse 理论给出小图情形的精确下界

若 $\phi$ 的所有不动点非退化，则 $F$ 为紧环面上的 Morse 函数。环面 $T^{2n}$ 的 Betti 数可由圆周的同调及 Künneth 公式得 $\binom{2n}{j}$。Morse 不等式给每个指数 $j$ 的临界点数 $c_j$ 至少为此 Betti 数；所以

$$
\boxed{\#\operatorname{Fix}(\phi)=\sum_{j=0}^{2n}c_j
\ \ge \sum_{j=0}^{2n}\binom{2n}{j}=2^{2n}.}
\tag{39.4}
$$

更强的逐指数下界为 $c_j\ge\binom{2n}{j}$。这就是平坦环面、全局中点图足够小且非退化的情形中，Hamilton 不动点的 Arnold 型下界。证明关键是能把整个图放在一张全局生成函数坐标中；对任意大的 Hamilton 变换，图可能不能如此表示，故本章并不声称仅靠这一普通 Morse 函数论证已经证明一般 Arnold 猜想。

这个小图下界还可精确达到。令

$$
F_\varepsilon(q,p)=\varepsilon\sum_{i=1}^n
\bigl[\cos(2\pi q_i)+\cos(2\pi p_i)\bigr],\qquad
0<\varepsilon<\frac1{4\pi^2(n+1)}.
$$

其生成位移 $w=(F_p,-F_q)$ 满足 $\|w\|_\infty\le2\pi\varepsilon\sqrt{2n}<1$、$\|Dw\|_\infty\le4\pi^2\varepsilon<2$。每个坐标可独立取零或 $1/2$ 给一个临界点，Hessian 对角项非零；在零处对应负方向，在 $1/2$ 处为正方向。故恰有 $2^{2n}$ 个非退化固定点，第 $j$ 指数的数目恰为 $\binom{2n}{j}$。这里通过小图构造的是一个确定的辛映射；不需要假定它就是原生成函数 $F_\varepsilon$ 的自治 Hamilton 流在时间一的映射。

## 39.3 缩放中点位移时的 Conley–Zehnder 指标

对不动点 $m_0$，考虑第 38 章的生成位移缩放同位 $\phi_s$。因为 $w(m_0)=0$，该点在所有 $s$ 下均固定。在线性常平直标架中，沿此定点得到矩阵路径

$$
A(s)=D\phi_s(m_0)=(I+sW/2)(I-sW/2)^{-1}.
\tag{39.5}
$$

它是辛路径（由 $\phi_s$ 保辛，亦可由 $W$ 的无穷小辛条件验证）。若 $m_0$ 非退化，则 $W$ 可逆，并且对 $0<s\le1$ 有

$$
A(s)-I=sW(I-sW/2)^{-1}
$$

可逆。因此特征值一的穿越仅发生在初端 $s=0$；这时 $\dot A(0)=W$。按[第 36 章](36_half_endpoint_maslov_and_conley_zehnder_crossings.md)的图穿越约定，穿越型为

$$
\Gamma_0(v,z)=\omega_0(v,Wz)=-H(v,z).
$$

最后一项利用 (39.3) 的对称性和辛形式的反对称性。若临界点的 Morse 指标为 $j$，$H$ 有 $j$ 个负特征值及 $2n-j$ 个正特征值，故 $\Gamma_0$ 的签名为 $2j-2n$。初端半权规则于是给

$$
\boxed{\mu_{\rm CZ}(\phi_s,m_0)=j-n.}
\tag{39.6}
$$

符号与本书的逆时针小旋转指标为正的约定相容；不能把 (39.3) 本身直接当作穿越型。也须说明这里计算的是明确构造的缩放中点位移路径及常平直标架下的指标；若另给一条不同 Hamilton 同位，不能仅凭相同终点就未经证明断言所有路径的指标相等。

## 39.4 局部不动点符号与指标奇偶

在标准坐标中写 $\omega_0(v,z)=v^{\mathsf T}Jz$，其中 $J=\begin{pmatrix}0&I\\-I&0\end{pmatrix}$。由 (39.3) 对称性，有 $H=W^{\mathsf T}J=-JW$（这里 $H$ 也表示 Hessian 矩阵），即 $W=JH$。由于 $\det J=1$，故 $\operatorname{sgn}\det W=\operatorname{sgn}\det H=(-1)^j$。从 (39.2) 还可知

$$
\det(D\phi-I)=\det W\big/\det(I-W/2).
$$

分母为正，因为所有 $I-sW/2$（$0\le s\le1$）可逆，且行列式从一连续变化而不能越零。环境维数 $2n$ 为偶数，故 $\det(I-D\phi)=\det(D\phi-I)$。非退化固定点的局部 Lefschetz 符号（即局部零点度的符号）因此为

$$
\boxed{\operatorname{sgn}\det(I-D\phi(m_0))
=(-1)^j=(-1)^{n+\mu_{\rm CZ}}.}
\tag{39.7}
$$

这与[第 37 章的 Conley–Zehnder 奇偶公式](37_symplectic_cayley_charts_and_conley_zehnder_parity.md)一致，不过还经生成函数给出了完整的指数。最后，由 Morse 的交错临界数公式，全部这种局部符号的和为 $\sum_j(-1)^j c_j=\chi(T^{2n})=0$（$n\ge1$）。异号不动点的数量平衡，完全不意味着不动点可以都消去；例如 (39.4) 的无符号下界仍然强制它们存在。这也显示不同指标不变量观察的是不同的信息。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 在二维环面取 $F=\varepsilon[\cos(2\pi q)+\cos(2\pi p)]$，$\varepsilon>0$ 足够小。列出四个不动点、各自 Morse 指标、缩放路径 Conley–Zehnder 指标及局部不动点符号。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 在四维标准环面的近恒等且不动点均非退化的 Hamilton 映射中，按 (39.4) 分别求各 Morse 指数的不动点下界，以及总数下界。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 在一个二维小图的不动点，设生成函数 Hessian 是 $H=\operatorname{diag}(1/2,-1/2)$。计算 $W=JH$、$D\phi$、局部 Lefschetz 符号及缩放路径的 Conley–Zehnder 指标。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 若小图的生成函数为 $F=\varepsilon\cos(2\pi q)$（二维环面，非零 $\varepsilon$ 足够小），求不动点集，指出为什么不能应用第 39.2 节的非退化 Morse 计数。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 对任意非退化小图不动点，证明缩放线性路径没有内部穿越且其初端穿越型为负 Hessian。再核对若 $n=3,j=4$，其 Conley–Zehnder 指标和局部符号各为何。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
