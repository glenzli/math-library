# 第十二章　频率写在边界上：圆盘与圆环的 Steklov 模态

在 Dirichlet 或 Neumann 问题里，本征值出现在域内方程；Steklov 问题则要求域内完全调和，把本征值放到边界上。这样，同一个试验函数的能量仍从域内算，测量振幅却要去边界上算，因而长度而不是面积成为自然的尺度。圆盘的调和 Fourier 模态给出整数倍的基频；把中心挖成一个孔后，同一个角频率却要同时在内、外两个边界满足条件。本章先把第一正本征值写成变分问题，再把圆环的每个角频率化成两端振幅的二阶矩阵，分清径向交换与角向振荡究竟哪一个先出现。

## 12.1 支撑点在边界的变分问题

设 $\Omega\subset\mathbb R^2$ 为有界连通光滑域，$\nu$ 为边界外单位法向。**Steklov 本征问题**是
$$
\Delta u=0\text{ 在 }\Omega,\qquad \partial_\nu u=\sigma u\text{ 在 }\partial\Omega .
\tag{12.1}
$$
用 Green 公式弱写成对所有 $v\in H^1(\Omega)$ 都有
$$
\int_\Omega\nabla u\cdot\nabla v\,dA
=\sigma\int_{\partial\Omega}uv\,ds .
\tag{12.2}
$$
边界积分用 $H^1$ 的迹。若 $u$ 非零且满足这式，则其边界迹非零：迹若为零，取 $v=u$ 即知 $u$ 常值，再用迹为零得矛盾。取 $v=u$ 还说明 $\sigma\ge0$，等于零恰对应常数；若 $\sigma>0$，取 $v=1$ 得 $\int_{\partial\Omega}u\,ds=0$。因此正模态垂直于常数所用的是边界测度，不是域面积。

**定理 12.1（第一正 Steklov 值的 Rayleigh 公式）。** 若 $L=|\partial\Omega|$，则
$$
\sigma_1(\Omega)=
\min_{\substack{u\in H^1(\Omega),\ \int_{\partial\Omega}u\,ds=0\\
                 \int_{\partial\Omega}u^2\,ds>0}}
\frac{\displaystyle\int_\Omega|\nabla u|^2\,dA}
     {\displaystyle\int_{\partial\Omega}u^2\,ds}>0 .
\tag{12.3}
$$
达到最小值的函数满足 (12.2)。

**证明。** 先在边界均值为零的空间上建立 $\|u\|_{L^2(\Omega)}\le C\|\nabla u\|_{L^2(\Omega)}$。否则有一列域内平方范数为一、梯度趋于零的函数。由 $H^1$ 有界，取域内强 $L^2$ 收敛且 $H^1$ 弱收敛的子列（Rellich 紧性）。极限梯度为零，故为常数；连续的迹与边界积分是有界线性操作，弱极限的边界均值依旧为零。因而极限常数只能是零，与域内范数为一矛盾。再对 (12.3) 的最小化列归一到边界平方范数为一。上述不等式给 $H^1$ 有界，光滑有界域的紧迹嵌入使一子列的迹在 $L^2(\partial\Omega)$ 强收敛，故限制条件传给弱极限。梯度范数弱下半连续，得到极小点，且其梯度不为零。

在边界均值为零的试验函数方向上对商求一阶导数，得到 (12.2)；对任意 $v$，先减其边界均值 $(1/L)\int_{\partial\Omega}v$，再用 $\int_{\partial\Omega}u=0$ 将常数补回即可。若某个正本征函数的值比该最小值小，它自己已经满足边界零均值，代入 (12.3) 矛盾，所以这确是第一正值。光滑域上的本征函数也可由标准 Robin 边界正则性提升为光滑解；以下具体圆形区域的计算可直接在其光滑模态上进行。$\square$

二维时，整体伸缩 $\Omega\mapsto r\Omega$ 保持梯度平方积分不变，边界平方范数乘 $r$。故 $\sigma_1(r\Omega)=\sigma_1(\Omega)/r$，而 $\sigma_1(\Omega)|\partial\Omega|$ 是无量纲的形状量。

## 12.2 圆盘：一条边界只需一个振幅

在半径 $R$ 的圆盘中，对角频率 $k\ge1$，光滑调和函数的径向系数只能为 $c r^k$，不能含 $r^{-k}$；零频的 $\log r$ 项也因中心光滑被排除。这可将 Fourier 展开代入 $\Delta$ 的极坐标表达得到。于 $r=R$，比值 $f'(R)/f(R)=k/R$，因此所有正 Steklov 值是
$$
\sigma=\frac{k}{R},\qquad k=1,2,\ldots ,
\tag{12.4}
$$
每个重数为二，对应 $\cos(k\theta),\sin(k\theta)$ 两个角向模式；常数为单重零模。任一非零本征函数至少有一个非零角频率系数（或者非零零频系数），否则 Fourier 完备性给函数恒为零，所以没有漏掉其他本征值。特别地，第一正值乘周长总是 $2\pi$。

## 12.3 圆环：每个频率有两个边界方向

取 $\Omega_{a,b}=\{a<|z|<b\}$，$0<a<b$。置 $t=\log(r/a)\in(0,\ell)$、$\ell=\log(b/a)$；度量为 $r^2(dt^2+d\theta^2)$，故调和性变成 $u_{tt}+u_{\theta\theta}=0$。外法向导数在内、外两侧分别为 $-a^{-1}\partial_t$、$b^{-1}\partial_t$。设某角频率的轴向系数两端为 $\xi=f(0)$、$\eta=f(\ell)$。对 $k\ge1$，解 $f''=k^2 f$ 得
$$
f(t)=\xi\frac{\sinh(k(\ell-t))}{\sinh(k\ell)}
+\eta\frac{\sinh(kt)}{\sinh(k\ell)} .
$$
于是边界条件成为广义本征问题
$$
T_k \binom{\xi}{\eta}=\sigma
\begin{pmatrix}a&0\\0&b\end{pmatrix}\binom{\xi}{\eta},\qquad
T_k=k\begin{pmatrix}
\coth(k\ell)&-\operatorname{csch}(k\ell)\\
-\operatorname{csch}(k\ell)&\coth(k\ell)
\end{pmatrix}.
\tag{12.5}
$$
这里 $\operatorname{csch} t=1/\sinh t$。矩阵把两端值变成 $(-f'(0),f'(\ell))$；边界弧长上的 $a,b$ 才在右侧出现。零频时 $f$ 为仿射函数，矩阵是 $\ell^{-1}\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$，广义本征值为 $0$ 和 $(a+b)/(ab\ell)$。

**定理 12.2（圆环的频率分支）。** 对 $k\ge1$，两支本征值是
$$
\sigma_{k,\pm}
=\frac{k}{2ab}
\left((a+b)\coth(k\ell)\ \pm\sqrt{(a+b)^2\coth^2(k\ell)-4ab}\right).
\tag{12.6}
$$
圆环的第一正本征值为 $\sigma_{1,-}$，重数为二。

**证明。** 将 (12.5) 作行列式展开，并用 $\coth^2-\operatorname{csch}^2=1$，得到
$ab\,\sigma^2-k(a+b)\coth(k\ell)\sigma+k^2=0$，即 (12.6)。对固定两端数据，解 $f''=k^2 f$ 是
$$
\int_0^\ell\bigl((f')^2+k^2f^2\bigr)\,dt
$$
的唯一最小者：对任一端点为零的扰动，交叉项由分部积分消失，新增项严格非负。其最小值等于 $-\xi f'(0)+\eta f'(\ell)$，即 $T_k$ 的二次型。除以 $a\xi^2+b\eta^2$ 后在非零端点数据中最小化，得到 $\sigma_{k,-}$。若 $k'>k\ge1$，取 $k'$ 分支的最优端点及其非零延拓，换成 $k$ 后能量严格下降，再在所有端点里取最小值只可能更小，故 $\sigma_{k',-}>\sigma_{k,-}$。

要和零频正模比较，在 $k=1$ 取端点 $\xi=\eta=1$，其商为 $2\tanh(\ell/2)/(a+b)<2/(a+b)$。而 $(a+b)^2/(ab)=2+2\cosh\ell>2\ell$，例如用 $\cosh\ell\ge1+\ell^2/2$ 即可验证，故零频正值 $(a+b)/(ab\ell)>2/(a+b)$。于是最小正值出现在 $k=1$ 的较小分支，两端矩阵的两根不同，且 Fourier 模态只能是这一分支；它各配一条正弦和余弦，给重数二。$\square$

比较两端振幅的带权矩阵，已足以看出开一个孔后不只是多一个「边界副本」：它新增了连到两个边界的径向自由度，也改变了角向模式的两个振幅如何共同参与 Rayleigh 商。

对照阅读：Alexandre Girouard、Iosif Polterovich，[Spectral geometry of the Steklov problem](https://arxiv.org/abs/1411.6567)，Steklov 变分谱问题与等周型估计。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 将域按尺度 $\lambda>0$ 放大，把原函数拉到新域上，逐项计算二维 Dirichlet 能量、边界平方积分和边界均值约束如何变，并得出任一 Steklov 本征值的缩放规则。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 在半径 $R$ 的圆盘上，以 $u(x,y)=x$ 计算 Rayleigh 商，并说明 $x,y$ 为什么都属于第一正本征空间。若用域内平方积分作分母，则 $x$ 的商成什么量级？

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 对圆环的零角频率，直接用仿射函数 $f(t)=A+Bt$ 求非零本征值和端点振幅关系。验证所得模式的边界均值为零，但两个边界分量的均值分别不为零。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 从 (12.5) 的等振幅试验端点出发，证明薄圆环 $\ell=\log(b/a)\downarrow0$ 时 $\sigma_1|\partial\Omega_{a,b}|\to0$。不能只把谱的缩放规律当成这个极限的证明。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 令 $b=1,a=1/2$。算 $k=1$ 的两支 Steklov 值和边界长度，再判断第一正值乘周长是否小于 $2\pi$，无需小数近似。

</div>
