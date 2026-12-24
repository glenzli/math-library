# 第八十章 复 Dedekind Eta 的模变换与拟模形式 E2

第79章在纯虚参数上证明了 Dedekind eta 乘积的倒数变换。本章将乘积扩展到整个复上半平面，通过全纯性及解析平方根的确定选择得到复反演公式；随后对 eta 乘积取对数导数，产生一个含因子和的 Fourier 级数。其变换律不完全符合权二模形式，而带有一个确定的非齐次项，这就是拟模形式 $E_2$ 的基本来源。

## 80.1 上半平面乘积与解析平方根

记 $\mathbb H=\{\tau\in\mathbb C:\operatorname{Im}\tau>0\}$，$q=e^{2\pi i\tau}$（这里 $q$ 是 eta 的乘积参数，与此前 theta nome 的平方关系应区分）。定义

$$
\eta(\tau)=e^{\pi i\tau/12}\prod_{n=1}^\infty(1-q^n).
$$

对任意紧集 $K\subset\mathbb H$，有 $|q|\le r_K<1$，故 $\sum |q^n|$ 一致收敛。可用解析对数

$$
\log\eta(\tau)=\frac{\pi i\tau}{12}-\sum_{n=1}^\infty\sum_{j=1}^\infty\frac{q^{nj}}j
$$

定义一个全纯函数，双重级数在紧集绝对一致收敛，因为 $\sum_j r^{nj}/j\le r^n/(1-r^n)$，再对 $n$ 求和有限。由指数还原即为上述乘积，所以 $\eta$ 在上半平面全纯且无零点。复指数前因子明确为 $e^{\pi i\tau/12}$，而不是先把 $q$ 当成任意复数再对 $q^{1/24}$ 随意选支。

当 $\tau=it$、$t>0$，该定义退化为第79章的正实值 eta。设 $S\tau=-1/\tau$。由于 $\operatorname{Re}(-i\tau)>0$，可取右半平面解析平方根 $\sqrt{-i\tau}$，它在纯虚正参数上为 $\sqrt t>0$。第79章的实变换就是 $\eta(i/t)=\sqrt t\,\eta(it)$；两边作为 $\tau$ 的全纯函数在虚轴正半段上一致，恒等定理给

$$
\boxed{\eta(-1/\tau)=\sqrt{-i\tau}\,\eta(\tau).}
$$

另从乘积定义可见 $q$ 在 $\tau\mapsto\tau+1$ 下不变，指数前因子乘 $e^{\pi i/12}$，故

$$
\eta(\tau+1)=e^{\pi i/12}\eta(\tau).
$$

这两条全纯公式已经固定相位；若尝试不指定平方根分支就对复 theta 乘积取三次根，则无法直接获得这种精确变换。

## 80.2 判别式的整权模变换

定义

$$
\Delta(\tau)=\eta(\tau)^{24}=q\prod_{n\ge1}(1-q^n)^{24}.
$$

它在 $\mathbb H$ 无零点，而 $q\to0$ 时 $\Delta=q(1+O(q))$，即在无穷端参数 $q$ 中有一个简单零点。上述 eta 变换取24次幂得

$$
\Delta(\tau+1)=\Delta(\tau),\qquad
\Delta(-1/\tau)=\tau^{12}\Delta(\tau).
$$

若全纯函数 $f$ 对所有 $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in SL_2(\mathbb Z)$ 满足 $f(\gamma\tau)=(c\tau+d)^k f(\tau)$（$\gamma\tau=(a\tau+b)/(c\tau+d)$），并在 $q=0$ 有全纯展开，则称为权 $k$ 的模形式；在 $q=0$ 展开常数项为零的称为尖点形式。矩阵 $S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$、$T=\begin{pmatrix}1&1\\0&1\end{pmatrix}$ 生成 $SL_2(\mathbb Z)$：对第一列 $(a,c)$，可通过左乘 $T$ 的整数幂及 $S$ 执行 Euclid 算法直至下分量为零，此时行列式一只留下 $T$ 的幂及 $-I=S^2$。因为权因子满足复合乘积恒等式，两条生成元公式足够推出 $\Delta$ 的权12变换。因此 $\Delta$ 是权12尖点形式。

## 80.3 对数导数与因子和

定义 $D_\tau=(2\pi i)^{-1}d/d\tau$，在 $q$ 表示下为 $q d/dq$。由第80.1节的紧集一致收敛（导数级数在稍大的紧邻域上同样一致），

$$
D_\tau\log\eta(\tau)=\frac1{24}-\sum_{n=1}^\infty\frac{nq^n}{1-q^n}
=\frac1{24}-\sum_{m=1}^\infty \sigma_1(m) q^m,
\quad \sigma_1(m)=\sum_{n\mid m}n.
$$

最后一步将 $nq^n/(1-q^n)=\sum_{j\ge1}n q^{nj}$ 依总次数重排，绝对收敛保证合法。故全纯函数

$$
E_2(\tau)=1-24\sum_{m\ge1}\sigma_1(m)q^m
=24 D_\tau\log\eta(\tau)=\frac{D_\tau\Delta(\tau)}{\Delta(\tau)}
$$

是 eta（或判别式）的对数导数。由 q 级数，它在 $T$ 下不变。

## 80.4 非齐次变换与非全纯修正

对 eta 反演公式取对数导数；无须另选复对数，因为乘积无零点，直接将微分除以原函数即可：

$$
\frac{1}{\tau^2}\frac{\eta'(-1/\tau)}{\eta(-1/\tau)}
=\frac1{2\tau}+\frac{\eta'(\tau)}{\eta(\tau)} .
$$

乘 $24/(2\pi i)$ 及 $\tau^2$，得到

$$
\boxed{E_2(-1/\tau)=\tau^2 E_2(\tau)+\frac{6\tau}{\pi i}.}
$$

后项非零，因此 $E_2$ 不是通常的全纯权二模形式。取 $\tau=i$ 为反演固定点，有 $E_2(i)=-E_2(i)+6/\pi$，故 $E_2(i)=3/\pi$。这给一个精确的因子和级数值。

另记 $y=\operatorname{Im}\tau>0$，构造

$$
E_2^*(\tau)=E_2(\tau)-\frac3{\pi y}.
$$

在 $\tau\mapsto-1/\tau$ 下，虚部为 $y/|\tau|^2$，而 $|\tau|^2-\tau^2=-2iy\tau$，故

$$
E_2^*(-1/\tau)-\tau^2E_2^*(\tau)
=\frac{6\tau}{\pi i}-\frac{3(|\tau|^2-\tau^2)}{\pi y}=0.
$$

平移也保持 $y$，所以 $E_2^*$ 满足普通权二模变换；代价是加入的 $1/y$ 不全纯。此处不能将它误称为全纯模形式，我们只是恢复了齐次的变换律。下一章将直接从二维格点级数构造权四与权六的全纯模形式，并用它们重建本章的 $\Delta$。

## 习题

<div data-mb-exercise="ch80-ex01">

证明 $\eta$ 在 $\mathbb H$ 上全纯且无零点，并解释从虚轴的倒数变换推广到全上半平面时所使用的平方根分支与恒等定理。

</div>
<div data-mb-exercise="ch80-ex02">

计算 $\Delta(\tau)$ 在 $q=0$ 的前三项非零系数（即 $q,q^2,q^3$）。

</div>
<div data-mb-exercise="ch80-ex03">

写出 $E_2(\tau)$ 的常数项及 $q,q^2,q^3,q^4$ 的系数。由此说明它的 $T$ 变换。

</div>
<div data-mb-exercise="ch80-ex04">

将 $E_2$ 的反演律连续应用两次，证明非齐次修正项恰相消。再取 $\tau=i$ 得一个实指数因子和恒等式。

</div>
<div data-mb-exercise="ch80-ex05">

证明 $E_2^*$ 对任意 $SL_2(\mathbb Z)$ 元素齐次地按权二变换，并计算 $\partial_{\bar\tau}E_2^*$，说明它为何不是全纯函数。

</div>

[本章习题解答](SOLUTIONS.md#第八十章)
