# 第一百零八章　分数阶 Sobolev 能量的 Fourier 表示与端点极限

分数阶 Sobolev 能量可以通过两点差分的加权平方积分定义，也可通过 Fourier 频率上的分数次幂定义。本章在全空间的平方可积函数类中证明二者的精确恒等式，求出依赖维数和分数阶指数的归一化常数，再研究非齐次空间、插值及零阶和一阶端点极限。

## 108.1　二次差分能量与 Fourier 规范

固定维数 $d\ge1$，$0<s<1$。采用酉 Fourier 变换
$$
\widehat u(\xi)=(2\pi)^{-d/2}\int_{\mathbb R^d}e^{-ix\cdot\xi}u(x)\,dx .
$$
先令 $u$ 为 Schwartz 函数，也允许复值。定义 Gagliardo 半范数的平方（双积分对有序点对计数，不加 $1/2$）
$$
[u]_{s,2}^2=\int_{\mathbb R^d}\int_{\mathbb R^d}
\frac{|u(x)-u(y)|^2}{|x-y|^{d+2s}}dx\,dy.
$$
令差向量 $h=y-x$，内层积分为 $\|u(\cdot+h)-u\|_2^2$。当 $|h|\le1$，由沿线积分 $u(x+h)-u(x)=\int_0^1 h\cdot\nabla u(x+\theta h)d\theta$ 和 Minkowski 得 $\|u(\cdot+h)-u\|_2\le |h|\|\nabla u\|_2$；当 $|h|\ge1$，三角不等式给界 $2\|u\|_2$。因此原点附近的径向积分由 $\int_0^1 r^{1-2s}dr$ 控制，无穷远处由 $\int_1^\infty r^{-1-2s}dr$ 控制。上述两个控制积分在 $0<s<1$ 时均有限。

对于一般的 $u\in L^2(\mathbb R^d)$，同样以任一可测代表元定义双积分（对角线处置零），允许值为 $+\infty$；更换零测集上的代表元不影响积分。平移变换公式及 Plancherel 定理给
$$
\int|u(x+h)-u(x)|^2dx
=\int |e^{ih\cdot\xi}-1|^2|\widehat u(\xi)|^2d\xi .
$$
应用 Tonelli 定理（无需事先知道能量有限）便得到
$$
[u]_{s,2}^2=\int_{\mathbb R^d}|\widehat u(\xi)|^2
\left(\int_{\mathbb R^d}\frac{|e^{ih\cdot\xi}-1|^2}{|h|^{d+2s}}dh\right)d\xi .
$$
若 $\xi\ne0$，先旋转坐标，将 $\xi/|\xi|$ 移至第一坐标方向，再按 $|\xi|$ 缩放 $h$，内层等于 $C_{d,s}|\xi|^{2s}$，其中
$$
C_{d,s}=\int_{\mathbb R^d}\frac{2(1-\cos h_1)}{|h|^{d+2s}}dh.
$$
$\xi=0$ 时内层零，公式也成立。该常数有限且严格为正，因为当 $|h|\le1$ 时分子至多 $|h|^2$、当 $|h|\ge1$ 时至多四，并在非空开集严格正。因此对所有 $L^2$ 函数有扩展值恒等式
$$
\boxed{[u]_{s,2}^2=C_{d,s}\int |\xi|^{2s}|\widehat u(\xi)|^2d\xi.}
$$

## 108.2　高斯积分与 Gamma 积分计算

由 Gamma 积分表示，
$$
|h|^{-d-2s}=\frac1{\Gamma(d/2+s)}\int_0^\infty t^{d/2+s-1}e^{-t|h|^2}dt,
\qquad h\ne0.
$$
被积因子 $1-\cos h_1$ 非负，由 Tonelli 定理可交换积分次序。高斯函数的 Fourier 积分给
$$
\int_{\mathbb R^d}(1-\cos h_1)e^{-t|h|^2}dh
=(\pi/t)^{d/2}(1-e^{-1/(4t)}).
$$
故
$$
C_{d,s}=\frac{2\pi^{d/2}}{\Gamma(d/2+s)}\int_0^\infty t^{s-1}(1-e^{-1/(4t)})dt .
$$
置 $r=1/(4t)$，剩余积分为 $4^{-s}\int_0^\infty r^{-s-1}(1-e^{-r})dr$。利用分部积分，其边界项 $r^{-s}(1-e^{-r})$ 在零点附近趋零（因为 $s<1$），无穷远处也趋零（$s>0$），所以
$$
\int_0^\infty r^{-s-1}(1-e^{-r})dr
=\frac1s\int_0^\infty r^{-s}e^{-r}dr=\frac{\Gamma(1-s)}s .
$$
由此得到
$$
\boxed{C_{d,s}=\frac{2\pi^{d/2}\Gamma(1-s)}{4^s s\,\Gamma(d/2+s)}.}
$$
例如 $d=1,s=1/2$ 时 $C_{1,1/2}=2\pi$。该常数依赖于酉 Fourier 规范及双积分的有序计数；改用 $e^{-2\pi ix\cdot\xi}$ 或在双积分前乘 $1/2$ 会改变对应频率因子或常数。

## 108.3　非齐次空间、稠密性与插值

定义非齐次 Fourier Sobolev 空间
$$
H^s(\mathbb R^d)=\left\{u\in L^2:
\|u\|_{H^s}^2:=\int(1+|\xi|^2)^s|\widehat u(\xi)|^2d\xi<\infty\right\}.
$$
由于 $0<s<1$，对 $a\ge0$，$\max(1,a^s)\le(1+a)^s\le1+a^s$。右侧不等式可由 $(1+a)^s-a^s$ 对 $a>0$ 递减且在零为一得到。另一方面 $\max(1,a^s)\ge(1+a^s)/2$。因此
$$
\frac12(\|u\|_2^2+C_{d,s}^{-1}[u]_{s,2}^2)
\le\|u\|_{H^s}^2
\le\|u\|_2^2+C_{d,s}^{-1}[u]_{s,2}^2.
$$
两种非齐次范数决定同一个空间。Fourier 变换是该空间到带正权 $(1+|\xi|^2)^s$ 的加权 $L^2$ 空间的等距同构，故 $H^s$ 为 Hilbert 空间。Schwartz 函数在其中稠密：先截断频域到有限半径，使加权尾趋零，再在稍大的球内用紧支撑光滑函数作 $L^2$ 逼近（此处权有共同有限上下界），最后反变换这些紧支撑光滑频域函数得到 Schwartz 函数。

若 $u\in H^1$，Hölder 在频域给直接插值
$$
\|u\|_{H^s}^2
=\int ((1+|\xi|^2)|\widehat u|^2)^s(|\widehat u|^2)^{1-s}
\le \|u\|_{H^1}^{2s}\|u\|_2^{2(1-s)}.
$$
同样对齐次能量有 $\int|\xi|^{2s}|\widehat u|^2\le\|\nabla u\|_2^{2s}\|u\|_2^{2(1-s)}$。这里 $H^1$ 与弱一阶导数平方可积的等价性由 Fourier 的弱导数特征及 Plancherel 得到。

## 108.4　缩放关系及归一化端点极限

令 $u_\lambda(x)=u(\lambda x)$，$\lambda>0$。直接在空间变量的双重积分中换元，得到
$$
\|u_\lambda\|_2^2=\lambda^{-d}\|u\|_2^2,\qquad
[u_\lambda]_{s,2}^2=\lambda^{2s-d}[u]_{s,2}^2.
$$
这与频域 $\widehat{u_\lambda}(\xi)=\lambda^{-d}\widehat u(\xi/\lambda)$ 得到的同一尺度一致。非齐次范数含有两种不同尺度的部分，所以并不是齐次的。

当 $s\uparrow1$，使用 $\epsilon\Gamma(\epsilon)=\Gamma(1+\epsilon)\to1$（$\epsilon=1-s$），得
$$
\lim_{s\uparrow1}(1-s)C_{d,s}
=\frac{\pi^{d/2}}{2\Gamma(d/2+1)} .
$$
若 $u\in H^1$，则 $|\xi|^{2s}\to|\xi|^2$，且 $|\xi|^{2s}\le1+|\xi|^2$，由支配收敛与 Plancherel，
$$
\lim_{s\uparrow1}(1-s)[u]_{s,2}^2
=\frac{\pi^{d/2}}{2\Gamma(d/2+1)}\|\nabla u\|_2^2.
$$
另一方面 $s\downarrow0$ 时 $sC_{d,s}\to 2\pi^{d/2}/\Gamma(d/2)$，对任意 $u\in H^{s_0}$、某 $s_0>0$（可取 $s_0<1$），$|\xi|^{2s}\to1$ 几乎处处且在 $s\le s_0$ 时被 $1+|\xi|^{2s_0}$ 控制，故
$$
\lim_{s\downarrow0}s[u]_{s,2}^2=\frac{2\pi^{d/2}}{\Gamma(d/2)}\|u\|_2^2.
$$
对满足相应假设的非零函数，两个正的归一化极限说明未归一化的分数能量在对应端点发散（非零的 $L^2$ 函数不可能具有零弱梯度）。反向地，若 $u\in L^2$ 且 $\liminf_{s\uparrow1}(1-s)[u]_{s,2}^2<\infty$，选实现有限下极限的序列，应用 Fourier 恒等式和 Fatou 得 $\int|\xi|^2|\widehat u|^2<\infty$，于是 $u\in H^1$。这给出一阶弱导数存在性的能量判据，不仅是光滑函数的形式极限。

## 108.5　习题

<div data-mb-exercise="ch108-ex01">

**习题 108.1（Gagliardo–Fourier 恒等式）。** 从平移差和 Plancherel 定理证明二次 Gagliardo 能量的 Fourier 恒等式，解释为何对所有 $L^2$ 函数都可允许无穷值。

</div>
<div data-mb-exercise="ch108-ex02">

**习题 108.2（精确积分常数）。** 利用高斯积分和 Gamma 积分求出精确常数，并核对 $C_{1,1/2}$。

</div>
<div data-mb-exercise="ch108-ex03">

**习题 108.3（非齐次空间与插值）。** 证明非齐次范数的等价性、Hilbert 完备性及 Schwartz 稠密性，并推导 Fourier 插值上界。

</div>
<div data-mb-exercise="ch108-ex04">

**习题 108.4（尺度及端点极限）。** 证明缩放关系，并分别计算 $s\uparrow1$ 与 $s\downarrow0$ 时的归一化能量极限。

</div>
<div data-mb-exercise="ch108-ex05">

**习题 108.5（一阶弱导数的能量判据）。** 设 $u\in L^2$ 且存在 $s_j\uparrow1$ 使 $(1-s_j)[u]_{s_j,2}^2$ 有界，证明它有平方可积的弱一阶导数，并给出相应梯度能量上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零八章)
