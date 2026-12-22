# 第七章　沿着复条带插出一个强型估计

上一章只要求算子能把和的输出控制住，代价是先截断后估计，最后多出一个随指数变化的常数。如果算子是复线性的，而且两个端点都给出完整范数，就能换一条路。我们不再把同一个函数切开，而是在一条复条带上重新调整简单函数的振幅。左右边恰好用两种端点范数，条带中间还原原函数。一个标量解析函数的最大模原理就足以把两个端点常数按几何权重合起来。

## 7.1 三线引理把两条边界的模传到中间

**引理 7.1（Hadamard 三线引理的有界版本）。** 设 $F$ 在闭条带 $\{z:0\le\operatorname{Re}z\le1\}$ 上有界连续，在内部解析。设 $|F(iy)|\le M_0$、$|F(1+iy)|\le M_1$ 对所有 $y\in\mathbb R$ 成立，其中 $M_0,M_1>0$。则对 $0\le\theta\le1$，
$$
|F(\theta+iy)|\le M_0^{1-\theta}M_1^\theta\qquad (y\in\mathbb R).
\tag{7.1}
$$

**证明。** 令
$$
G(z)=F(z)\exp\bigl(-(1-z)\log M_0-z\log M_1\bigr).
$$
它在两条竖边的模至多为 $1$，且在整条闭带有界。对 $\varepsilon>0$ 再乘 $e^{\varepsilon z(z-1)}$，记乘积为 $G_\varepsilon$。若 $z=x+iy$，该因子的模为 $e^{\varepsilon[x(x-1)-y^2]}$，在两条竖边上至多为 $1$，在 $y=\pm R$ 上至多为 $e^{-\varepsilon R^2}$，因为 $0\le x\le1$。固定 $\varepsilon$ 后，取 $R$ 足够大，使水平两边也有 $|G_\varepsilon|\le1$，再用有限矩形上的最大模原理。对任意固定条带内的 $z$，让矩形包含它，再令 $\varepsilon\downarrow0$，得到 $|G(z)|\le1$。撤去归一化就给出（7.1）。若某个端点上界为零，可先用正的上界替代，再令其趋零。水平边上的控制不可省略，练习 7.1 给出没有带内有界性时的反例。

## 7.2 用简单函数造出标量解析函数

对 $\sigma$-有限空间 $(X,\mu)$，记 $\mathcal S_X$ 为支撑测度有限的复值简单函数。对 $1\le q\le\infty$，共轭指数 $q'$ 由 $1/q+1/q'=1$ 给出，约定 $1/\infty=0$。我们将使用范数的配对读法：
$$
\|h\|_{L^q(Y)}
=\sup_{\substack{g\in\mathcal S_Y\\ \|g\|_{q'}\le1}}
  \left|\int_Y h g\,d\nu\right|.
\tag{7.2}
$$
这里是双线性配对，把共轭相位放进测试函数 $g$；对在每个有限测度集上可积的 $h$，两边允许同时为无穷。Hölder 不等式给上界。反向可先在有限测度集上把 $h$ 截到有限高度：对 $1<q<\infty$，用 $\overline{\operatorname{sgn}h}|h|^{q-1}$ 并归一化；对 $q=1$，用模至多 $1$ 的共轭相位；对 $q=\infty$，在 $\{|h|>t\}$ 内选有限正测度集，用共轭相位乘测度的倒数。测试函数都可在此有限测度集上由有界简单函数一致近似，按需将近似的 $L^{q'}$ 范数缩回不超过 $1$，因 $h$ 在该集可积，配对值收敛。最后扩大有限集和截断高度，或使 $t$ 逼近本性上确界，得到（7.2）。

**定理 7.2（Riesz–Thorin 插值）。** 设 $(X,\mu),(Y,\nu)$ 均 $\sigma$-有限，$T$ 是在 $\mathcal S_X$ 上的复线性算子，输出为复值可测函数。对 $i=0,1$，设 $1\le p_i,q_i\le\infty$，有
$$
\|Tf\|_{L^{q_i}(Y)}\le A_i\|f\|_{L^{p_i}(X)}
\qquad(f\in\mathcal S_X),
$$
其中 $A_i>0$。取 $0<\theta<1$，定义
$$
\frac1{p_\theta}=\frac{1-\theta}{p_0}+\frac{\theta}{p_1},\qquad
\frac1{q_\theta}=\frac{1-\theta}{q_0}+\frac{\theta}{q_1}.
\tag{7.3}
$$
若 $p_\theta<\infty$，则 $T$ 唯一延拓为从 $L^{p_\theta}(X)$ 到 $L^{q_\theta}(Y)$ 的有界线性算子，且
$$
\|Tf\|_{L^{q_\theta}(Y)}\le A_0^{1-\theta}A_1^\theta\|f\|_{L^{p_\theta}(X)}.
\tag{7.4}
$$

**证明（振幅在竖边换成所需幂次）。** 先取 $f\in\mathcal S_X,g\in\mathcal S_Y$，归一化 $\|f\|_{p_\theta}=\|g\|_{q_\theta'}=1$；零函数不需估计。在 $f(x)\ne0$ 处设
$$
f_z(x)=\operatorname{sgn} f(x)\,|f(x)|^{\,p_\theta((1-z)/p_0+z/p_1)},\qquad
\operatorname{sgn} f(x)=\frac{f(x)}{|f(x)|}.
$$
在 $f=0$ 处令 $f_z=0$，复幂按 $c^w=\exp(w\log c)$（$c>0$）解释。式（7.3）使 $f_\theta=f$。在第 $j$ 条竖边上，即 $z=j+\mathrm i y$、$j\in\{0,1\}$，若 $p_j<\infty$，则有 $|f_z|^{p_j}=|f|^{p_\theta}$，故 $\|f_z\|_{p_j}=1$；若 $p_j=\infty$，非零支撑上模为 $1$，故也有同样的归一化。

对于 $g$，当 $q_\theta'<\infty$ 时，以 $q_\theta',q_0',q_1'$ 替代上面相应的 $p$ 指数，定义同样形式的 $g_z$。由（7.3）对共轭指数也成立，得到 $g_\theta=g$ 且 $\|g_{j+\mathrm i y}\|_{q_j'}=1$。若 $q_\theta'=\infty$，则 $q_0'=q_1'=\infty$，直接令 $g_z=g$，无须给无穷指数赋予复幂。

**证明（用解析函数和范数对偶收尾）。** 定义 $F(z)=\int_Y (T f_z)g_z\,d\nu$。将 $f_z,g_z$ 在各自有限个非零原值所在的集合上展开，$F$ 是有限个解析系数的乘积乘以固定数 $\int_D T\mathbf1_E\,d\nu$ 后相加；这些积分由端点范数和 $D$ 的有限测度保证存在。这里用了 $T$ 的复线性。各复幂的模只随 $\operatorname{Re}z$ 变，所以 $F$ 在闭条带有界连续，且内部解析。端点 Hölder 不等式给出
$$
|F(j+\mathrm i y)|\le \|T f_{j+\mathrm i y}\|_{q_j}\|g_{j+\mathrm i y}\|_{q_j'}\le A_j .
$$
三线引理便得到 $|\int (Tf)g|\le A_0^{1-\theta}A_1^\theta$。撤去归一化，再由（7.2）得到（7.4）在简单函数上成立。最后用 $\mathcal S_X$ 在 $L^{p_\theta}(X)$ 的稠密性与目标空间完备性作唯一延拓。若 $p_\theta=\infty$，简单函数配对本身仍可取固定 $f_z=f$，但在一般无限测度空间上不能由有限测度支撑的简单函数稠密推出整个 $L^\infty$ 上的唯一延拓；这就是定理保留 $p_\theta<\infty$ 的原因。

## 7.3 圆周 Fourier 系数的一条范数曲线

令 $\mathbb T$ 的测度为 $dx/(2\pi)$（一整圈的质量为 $1$），输出 $\mathbb Z$ 上取计数测度。对简单函数先定义
$$
\widehat f(k)=\int_{\mathbb T} f(x)e^{-\mathrm i kx}\,\frac{dx}{2\pi},\qquad k\in\mathbb Z.
$$
第一端逐项取模给出 $\|\widehat f\|_{\ell^\infty}\le\|f\|_{L^1}$。第二端利用指数函数的正交性：对有限指标集 $F_0\subset\mathbb Z$，从 $f$ 中减去 $\sum_{k\in F_0}\widehat f(k)e^{\mathrm i kx}$，得到与这个有限维子空间正交的剩余项。比较平方范数有 $\sum_{k\in F_0}|\widehat f(k)|^2\le\|f\|_2^2$，让 $F_0$ 增大，得 $\|\widehat f\|_{\ell^2}\le\|f\|_2$。

对 $(p_0,q_0)=(1,\infty)$、$(p_1,q_1)=(2,2)$，式（7.3）给 $q_\theta=p_\theta'$，两端常数为 $1$，于是得到圆周上的 Hausdorff–Young 不等式
$$
\|\widehat f\|_{\ell^{p'}(\mathbb Z)}\le\|f\|_{L^p(\mathbb T)},\qquad 1\le p\le2.
\tag{7.5}
$$
端点由原估计给出。因圆周测度有限，$L^p$ 收敛蕴含 $L^1$ 收敛，每个 Fourier 系数都随之收敛；故延拓与上述积分定义一致。取 $f(x)=e^{\mathrm i k_0x}$，只有编号 $k_0$ 的系数为 $1$，两边范数都是 $1$，说明常数确实最佳。

上一章的弱型实插值容许次线性，能从尾估计提升到强型，但这里只给出有损的中间常数。Riesz–Thorin 允许输入输出指数不同，保留精确的几何权重，但要求复线性和两个强型端点。两条路各有自己的输入，不能把弱型端点直接塞进（7.4）。经典的解析族证明可与 [Tao 的 UCLA 247A 讲义第二讲](https://www.math.ucla.edu/~tao/247a.1.06f/notes2.pdf) 对读。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　取 $F(z)=\exp(\sin\pi z)$。验证在两条竖边上模恒等于 $1$，在条带内部却可以大于 $1$。具体指出引理 7.1 中哪条假设不满足。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　两点输入空间的测度均为 $1/2$，两点输出用计数测度。令 $T(f_0,f_1)=((f_0+f_1)/2,(f_0-f_1)/2)$，证明 $\|Tf\|_{\ell^4}\le \|f\|_{L^{4/3}}$，并找一个取得等号的非恒定输入。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　在 $X=(0,1)$ 上取 Lebesgue 测度，输出空间为两点计数测度。令 $Tf=(I_f,-2 I_f)$、$I_f=\int_0^1 2x f(x)\,dx$。求它的 $L^1\to\ell^1$、$L^\infty\to\ell^1$ 精确范数。比较 Riesz–Thorin 给出的 $L^2\to\ell^1$ 上界和实际精确范数。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　仍在单位总测度的圆周上，令 $Tf(x)=\int_{\mathbb T}k(y) f(x-y)\,dy/(2\pi)$，其中 $k(y)=2\mathbf1_{[0,\pi)}(y)$。只先估计 $L^1$ 与 $L^\infty$ 两个端点，再由定理 7.2 求每个 $1<p<\infty$ 的上界；判断这些上界是否达到。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　取有限支撑的系数 $a=(a_k)_{k\in\mathbb Z}$，令 $Sa(x)=\sum_k a_ke^{\mathrm i kx}$。证明 $\|Sa\|_{L^{p'}(\mathbb T)}\le\|a\|_{\ell^p}$（$1\le p\le2$），并解释怎样定义一般 $a\in\ell^p$ 时的输出。这个论证是否直接给出逐点收敛？

</div>
