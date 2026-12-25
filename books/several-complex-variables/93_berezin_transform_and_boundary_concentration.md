# 第九十三章　Berezin 变换与归一化核的边界集中

重现核向量一直用于把函数值写成内积；将这个向量归一化，再取它的模平方，则会产生一个依赖观测点的概率分布。以此对一般有界函数取平均，得到 Berezin 变换。它对全纯函数保持取值，对其他函数却往往产生平滑的平均。这一构造既与全纯 Hilbert 子空间上的 Toeplitz 算子联系密切，也能在单位球上刻画当观测点趋至边界时，概率质量集中于对应边界点的行为。

## 93.1　每个点对应一份概率测度

在有界域 $D\subset\mathbb C^n$ 内记归一核向量为
$$
            k_z(w)=\frac{K_D(w,z)}{\sqrt{K_D(z,z)}}.
$$
重现性质给 $\|K_D(\cdot,z)\|_2^2=K_D(z,z)$，因此 $k_z$ 的平方范数为 $1$。定义概率测度与 Berezin 变换（此处为函数型）
$$
             d\nu_z(w)=|k_z(w)|^2\,dV(w),\qquad
             B_D f(z)=\int_D f(w)\,d\nu_z(w).
\tag{93.1}
$$
对于有界可测函数 $f$，积分良定义，而且 $B_D1=1$、$\|B_D f\|_\infty\le\|f\|_{L^\infty}$，这里左侧可取逐点上确界，因为 $\nu_z$ 对 Lebesgue 测度绝对连续。它对实非负函数保持非负，是一个线性正的平均算子。

若 $h$ 是有界全纯函数，则 $h K_D(\cdot,z)\in A^2(D)$，对它用重现公式得
$$
       \int_D h(w)K_D(w,z)\overline{K_D(w,z)}\,dV(w)
                      =h(z)K_D(z,z).
$$
除以 $K_D(z,z)$，得到 $B_D h=h$，取共轭又有 $B_D\bar h=\bar h$。不过这不意味着对两类的乘积也保持恒等。Cauchy–Schwarz 或概率论的 Jensen 不等式给
$$
       B_D(|f|^2)(z)\ \ge\ |B_D f(z)|^2,\qquad
       B_D(|h|^2)(z)\ \ge\ |h(z)|^2
\tag{93.2}
$$
（后一式中 $h$ 有界全纯）。与单纯的核夹角不同，此处的概率测度包含在整个域上积分的空间信息。

## 93.2　坐标变换与 Toeplitz 算子

若 $F:D\to D'$ 双全纯，对 (13.1) 的核变换式取模平方并除以对角核，
$$
 \frac{|K_D(w,z)|^2}{K_D(z,z)}
      =|J_F(w)|^2
               \frac{|K_{D'}(F(w),F(z))|^2}{K_{D'}(F(z),F(z))}.
$$
因此 $\nu_z$ 经 $F$ 推前就是 $\nu'_{F(z)}$，其中 $|J_F|^2$ 恰是实 Jacobian 行列式。对任意有界可测 $f$ 于 $D'$，
$$
                 B_D(f\circ F)=(B_{D'}f)\circ F.
\tag{93.3}
$$
这说明概率平均的规则不依赖选用的全纯坐标。

令 $P:L^2(D)\to A^2(D)$ 为正交投影（全纯平方可积子空间闭，见第十二章）。对 $f\in L^\infty(D)$ 定义 Toeplitz 算子 $T_f:A^2(D)\to A^2(D)$，$T_f h=P(fh)$。由乘法算子范数及投影的压缩性，$\|T_f\|\le\|f\|_\infty$。在内积对第一变量线性的约定下，因为 $k_z\in A^2(D)$，
$$
            \langle T_f k_z,k_z\rangle
              =\langle f k_z,k_z\rangle
              =B_D f(z).
\tag{93.4}
$$
这即是符号函数 $f$ 的 Toeplitz 算子在归一核向量上的期望值。进一步，$\langle T_f h,g\rangle=\langle h,T_{\bar f}g\rangle$，故 $T_f^*=T_{\bar f}$。若 $f\ge0$ 几乎处处，则 $\langle T_f h,h\rangle=\int f|h|^2\,dV\ge0$，所以 $T_f$ 为正算子。即便 $f$ 不是全纯，压缩后仍能在全纯函数空间内进行运算。

## 93.3　单位球中的广义平均

在 $\mathbb B^n$ 中，核为 $K_D(w,z)=C(1-\langle w,z\rangle)^{-(n+1)}$，其中 $C=n!/\pi^n$。由此得
$$
      d\nu_z(w)
      =C\frac{(1-\|z\|^2)^{n+1}}
                    {|1-\langle w,z\rangle|^{2(n+1)}}\,dV(w).
\tag{93.5}
$$
在原点 $d\nu_0=C\,dV$，即归一化球体积分布。若 $\Phi_z$ 是将 $z$ 送至零的球自同构，由 (93.3)
$$
                B_D f(z)=C\int_D f(\Phi_z^{-1}(\eta))\,dV(\eta).
\tag{93.6}
$$
特别地，在 $z=0$ 取径向符号 $f(w)=F(\|w\|^2)$（$F$ 有界可测），实极坐标计算给
$$
           B_D f(0)=n\int_0^1F(t)t^{n-1}\,dt.
\tag{93.7}
$$
例如 $F(t)=t^m$，整数 $m\ge0$，结果为 $n/(n+m)$。

**命题 93.1。** 若 $f$ 在闭单位球上连续，则对任意边界点 $p$，
$$
                        \lim_{z\to p,\ z\in D}B_D f(z)=f(p).
\tag{93.8}
$$

**证明。** 固定 $\delta>0$，在 $w\in\overline D$、$\|w-p\|\ge\delta$ 的区域内，
$$
  1-\operatorname{Re}\langle w,p\rangle
       =\frac{\|w-p\|^2+1-\|w\|^2}{2}\ge\delta^2/2 .
$$
当 $\|z-p\|\le\delta^2/4$ 时，由 $\|w\|\le1$ 得 $|1-\langle w,z\rangle|\ge\delta^2/4$，因而 (93.5) 的密度在这个区域上统一不超过 $C(1-\|z\|^2)^{n+1}(4/\delta^2)^{2(n+1)}$，趋于零。该区域体积有限，所以其 $\nu_z$ 质量趋于零。

另一方面 $\nu_z$ 总质量为 $1$。任给 $a>0$，由连续性选 $\delta>0$ 使 $\|w-p\|<\delta$ 时 $|f(w)-f(p)|<a$。分成两部分估计，
$$
   |B_D f(z)-f(p)|\le a+
                2\|f\|_\infty\nu_z(\{w:\|w-p\|\ge\delta\}).
$$
先令 $z\to p$，再令 $a\downarrow0$ 即得。证毕。

这实际上说，若把所有 $\nu_z$ 看作闭单位球上的概率测度，则它们在观测点趋至边界时弱收敛到对应 Dirac 测度。但并非每个域、每个边界点都自动有此集中性质：例如穿孔球的核不能察觉被删去的单点，第九十章的等距延拓证明了这一点。

## 习题

<div data-mb-exercise="ch93-ex01">

**练习 93.1。** 在单位球原点计算 $B_D(w\mapsto |w_1|^2)(0)$，并验证 $B_D w_1(0)=0$，从而展示 Berezin 变换一般不保乘法。

</div>

<div data-mb-exercise="ch93-ex02">

**练习 93.2。** 在 $\Delta$ 上，以归一化单项式基直接计算 $T_{|w|^2}$ 的矩阵，求其特征值并验证其算子范数等于 $1$。

</div>

<div data-mb-exercise="ch93-ex03">

**练习 93.3。** 对有界全纯 $h$，证明 $T_h$ 是乘法算子，并由 (93.4) 得 $B_D h=h$。进一步写出 $T_{\bar h}$ 对归一核向量 $k_z$ 的作用。

</div>

<div data-mb-exercise="ch93-ex04">

**练习 93.4。** 在单位球上固定 $0<a<1$。求 $\nu_0(B(0,a))$。对任意 $z$，求集合 $\{\|\Phi_z(w)\|<a\}$ 的 $\nu_z$ 概率。

</div>

<div data-mb-exercise="ch93-ex05">

**练习 93.5。** 令 $D=\mathbb B^n\setminus\{0\}$（$n\ge2$），$f(w)=\|w\|^2$。沿 $z\to0$ 求 $B_D f(z)$ 的极限，并说明这给 (93.8) 直接推广到任意边界点带来什么反例。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
