# 第二章　圆周卷积的频率如何消失

刻度盘每天旋转一个角度，角度可以按天独立抽取。若每天只在零和一个固定的无理转角之间选择，那么到了第 $n$ 天，读数仍只可能落在有限个位置上。可是在固定宽度的窗口里统计，角度分布会逐渐接近均匀。理解这种现象需要说明读数以何种方式观察概率。

可以给刻度盘接上一支输出 $\cos x$ 的指针，重复试验并读出平均电压。也可以在所有当天可能出现的位置上贴一小点纸，再问读数是否落在纸上。前一个读数是固定的连续函数，后一个读数会随天数更换测试集合。先把连续指针的频率响应算出来，便能用同一个步长模型回答这两个问题。

## 2.1 把转角看成圆周上的概率

令 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$，以 $x+y$ 表示转角加法，单位点为 $0$。用最短圆弧长度作距离，取相应的 Borel $\sigma$ 代数。记 $m$ 为标准 Lebesgue 长度除以 $2\pi$ 后从 $[-\pi,\pi)$ 推到 $\mathbb T$ 的概率。平移一个周期区间后，可把跨过端点的部分平移回原区间，故连续周期函数的积分在平移下不变。对 Borel 指示函数也可用同样的换元，得 $m(A-t)=m(A)$。这种平移不变概率称为圆周的 Haar 概率。

**定义 2.1（圆周卷积、系数与弱收敛）。** 对圆周上的 Borel 概率 $\mu,\nu$，把积概率 $\mu\otimes\nu$ 通过连续映射 $(x,y)\mapsto x+y$ 推到 $\mathbb T$，所得概率记为 $\mu*\nu$。对整数 $k$，令

$$
\widehat\mu(k)=\int_{\mathbb T} e^{ikx}\,\mu(dx).
$$

指数在代表元改变 $2\pi$ 整数倍时保持原值，系数因而良定义。若对每个连续实值函数 $f:\mathbb T\to\mathbb R$ 都有 $\int f\,d\mu_n\to\int f\,d\mu$，记 $\mu_n\Rightarrow\mu$。圆周紧，故这种测试函数总是有界。复值测试通过实部与虚部分开处理。

**命题 2.2（合成变成相乘）。** 对每个整数 $k$，

$$
\widehat{\mu*\nu}(k)=\widehat\mu(k)\widehat\nu(k),\qquad
\widehat m(k)=\begin{cases}1,&k=0,\\0,&k\ne0.\end{cases}
$$

沿[第一章](01_finite_convolution_and_invariance.md)的方式令 $\mu^{*0}=\delta_0$ 并递推卷积。零步的每个系数都是 $1$。对 $n\ge1$，有 $\widehat{\mu^{*n}}(k)=\widehat\mu(k)^n$。又对任意概率 $\mu$ 有 $m*\mu=m$。

**证明。** 由推送公式和积测度积分，将 $e^{ik(x+y)}$ 拆成 $e^{ikx}e^{iky}$，这两个因子的绝对值均为 $1$，可分开积分。对均匀概率在一个周期上直接积分，非零整数频率的原函数在两端取值相同。幂公式由递推得出。对 $m*\mu$，给定第二个分量为 $y$ 后，平移 $m$ 仍给 $m$，故对任意 Borel 集的质量都和 $m$ 相同。$\square$

## 2.2 能从所有整数频率恢复多少信息

对每个 $k$ 单独得到极限以后，还需要通过有限组频率逼近任意连续读数。我们构造一个可积分的平滑得分，并直接检查逼近所需的两项性质。

**引理 2.3（Fejér 核的逼近）。** 对 $N\ge1$ 定义

$$
K_N(x)=\frac1N\left|\sum_{j=0}^{N-1}e^{ijx}\right|^2.
$$

它是非负三角多项式，关于 $m$ 的积分为 $1$。若 $f$ 为 $\mathbb T$ 上连续复值函数，

$$
f_N(x)=\int_{\mathbb T} f(x-y)K_N(y)\,m(dy)
$$

也是三角多项式，且 $\|f_N-f\|_\infty\to0$。

**证明。** 展开模平方，系数按差 $j-\ell$ 汇总，得

$$
K_N(x)=\sum_{|k|<N}\left(1-\frac{|k|}{N}\right)e^{ikx}.
$$

结合命题 2.2 可知其积分为 $1$。代入 $f_N$ 后，平移不变性以及变量 $z=x-y$ 的换元给出每项为常数 $\int f(z)e^{-ikz}\,m(dz)$ 乘以 $e^{ikx}$。此处取负号也保持 $m$，因为 $[-\pi,\pi)$ 上长度不随反向改变。

给定 $0<\delta\le\pi$。当代表元满足 $\delta\le |y|\le\pi$ 时，利用几何和公式得到

$$
K_N(y)\le\frac{1}{N\sin^2(\delta/2)}.
$$

事实上分子 $|1-e^{iNy}|$ 至多为 $2$，分母 $|1-e^{iy}|=2|\sin(y/2)|$。由 $f$ 的一致连续性，对任意 $\varepsilon>0$ 可取 $\delta$，使 $|y|<\delta$ 时 $|f(x-y)-f(x)|<\varepsilon$ 对所有 $x$ 成立。在这部分积分用核的总质量估计，在余下部分用 $2\|f\|_\infty$ 和核的上界，于是

$$
\|f_N-f\|_\infty\le
\varepsilon+\frac{2\|f\|_\infty}{N\sin^2(\delta/2)}.
$$

先固定 $\delta$ 令 $N$ 增大，再令 $\varepsilon$ 趋零，结论成立。$\square$

**定理 2.4（逐频率判别）。** 给定 $\mathbb T$ 上概率 $\lambda_n,\lambda$，有 $\lambda_n\Rightarrow\lambda$，当且仅当对每个 $k\in\mathbb Z$ 都有 $\widehat{\lambda_n}(k)\to\widehat\lambda(k)$。两份 Borel 概率若有相同的所有系数，则两者相同。圆周的 Haar 概率也是唯一的平移不变概率。

**证明。** 必要性直接来自 $e^{ikx}$ 的连续性。反过来，三角多项式只包含有限个频率，各项积分都收敛，故多项式的积分收敛。对连续 $f$，先取引理 2.3 的一个 $f_N$，使 $\|f_N-f\|_\infty<\varepsilon$。两份概率的积分从 $f$ 换成 $f_N$ 时，合计误差至多 $2\varepsilon$。再令 $n$ 增大，最后令 $\varepsilon$ 降到零。

相等的所有系数同样给出所有连续函数的积分相等。对非空闭集 $F$，连续函数 $x\mapsto\max(1-j\,d(x,F),0)$ 随正整数 $j$ 增大有界地趋于 $1_F$，因而两份概率在闭集上一致。空集质量都是零，开集由取补也一致。有限测度的唯一性原理保证，概率在一个含全空间、对有限交封闭的生成族上一致，就在它生成的 $\sigma$ 代数上一致。这里的开集族满足该原理。

若概率 $\lambda$ 平移不变，则 $\widehat\lambda(k)=e^{ikt}\widehat\lambda(k)$ 对每个 $t$ 成立。对 $k\ne0$ 取 $t=\pi/k$，得 $\widehat\lambda(k)=0$。它和 $m$ 的所有系数相同，故 $\lambda=m$。$\square$

## 2.3 哪一种转角会留下某个频率

**定理 2.5（卷积幂趋于均匀的条件）。** 给定 $\mathbb T$ 上的 Borel 概率 $\mu$。从单位点 $0$ 开始使用独立同律的转角，时刻 $n$ 的概率为 $\mu^{*n}$。有

$$
\mu^{*n}\Rightarrow m
\quad\Longleftrightarrow\quad
|\widehat\mu(k)|<1\quad\text{对每个 } k\ne0.
$$

等价地，对每个正整数 $k$，$\mu$ 在任意一个正 $k$ 边形顶点集上的质量都小于 $1$，这里顶点集合写为 $t+(2\pi/k)\mathbb Z$ 在 $\mathbb T$ 中的像，允许 $k=1$。

**证明。** 模长至多为 $1$，且非零频率的 $n$ 次幂趋零，当且仅当模长严格小于 $1$。用命题 2.2 和定理 2.4 得第一个判别。给定 $k>0$，若 $U\sim\mu$，令 $Z=e^{ikU}$，则

$$
\mathbb E|Z-\mathbb EZ|^2=1-|\mathbb EZ|^2.
$$

右侧为零当且仅当 $Z=\mathbb EZ$ 几乎处处。此时共同值在单位圆上，写为 $e^{ikt}$ 后，原像正是以 $t$ 起始的 $k$ 个等距顶点。集中在这种集合上的概率也显然使该频率模长为 $1$。最后，负频率和正频率互为共轭。$\square$

**例题 2.6（有限支持的步长）。** 取 $\mu=(\delta_0+\delta_\theta)/2$，其中 $\theta/(2\pi)$ 无理。若 $k\ne0$，$e^{ik\theta}\ne1$，单位圆上两个相异点的中点的模长严格小于 $1$，故 $\mu^{*n}\Rightarrow m$。时刻 $n$ 只可能取到 $0,\theta,\ldots,n\theta$。记这组点为 $F_n$，则 $\mu^{*n}(F_n)=1$ 而 $m(F_n)=0$。定义任意两份概率的总变差为 $\|\alpha-\beta\|_{\mathrm{TV}}=\sup_A|\alpha(A)-\beta(A)|$，上确界遍及 Borel 集。此处总变差距离在每一步都等于 $1$。每个固定非零频率虽然衰减，随 $n$ 选择的有限点集仍可辨认全部现有质量。

若观测窗口始终是一条固定的真弧 $I$，可用连续函数夹住指示函数 $1_I$。对 $\delta>0$，下界取 $\min\{1,d(x,(\operatorname{int}I)^c)/\delta\}$，上界取 $\max\{0,1-d(x,\overline I)/\delta\}$。两者只在弧端点的 $\delta$ 邻域内可能取不同值，那里在 $m$ 下的总质量至多为 $4\delta/(2\pi)$。按弱收敛先令 $n$ 增大，再令 $\delta$ 降到零，得到 $\mu^{*n}(I)\to m(I)$。端点计入与否都得到相同的极限。

**例题 2.7（一个频率留下的速度）。** 设 $\mu$ 相对于 $m$ 的密度为 $1+a\cos x$，$|a|\le1$。它的非零频率系数只在 $k=\pm1$ 可能非零，两处都等于 $a/2$。由定理 2.4 的唯一性，$\mu^{*n}$ 的密度为 $1+2(a/2)^n\cos x$，其中 $n\ge1$。这是非负函数，积分为 $1$。对积分为零的密度差 $g$，任一集合上的积分绝对值至多为其正部的积分，在 $\{g\ge0\}$ 上取到该上界。因此总变差为 $\frac12\int|g|\,dm$。一个周期内 $\int |\cos x|\,m(dx)=2/\pi$，于是

$$
\|\mu^{*n}-m\|_{\mathrm{TV}}=\frac{2}{\pi}|a/2|^n.
$$

第二个例子的速度来自已知的整个频率结构。只保留定理中的逐频率严格小于 $1$，可得到第一个例子这样的弱极限，不能据此填写同样的总变差界。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（卡在四个方向）。** 对 $\mu=\frac34\delta_0+\frac14\delta_{\pi/2}$，计算 $\widehat\mu(1),\widehat\mu(2),\widehat\mu(4)$，识别 $\mu^{*n}$ 的弱极限，说明它在圆周上的支集。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（两个带相位的频率）。** 设 $\mu$ 的密度为 $1+a\cos x+b\sin(2x)$，其中 $|a|+|b|\le1$。给出 $\mu^{*n}$ 相对于 $m$ 的密度。为什么初始的正弦项在某些时刻变成余弦项？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（起点可以消掉保留的频率）。** 初态服从 $\lambda$，与步长独立。证明 $\lambda*\mu^{*n}\Rightarrow m$ 的充要条件是，对每个 $k\ne0$ 且 $|\widehat\mu(k)|=1$，有 $\widehat\lambda(k)=0$。当 $\mu=(\delta_0+\delta_\pi)/2$、$\lambda$ 的密度为 $1+a\cos x$（$|a|\le1$）时，求一步后的概率。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（核的质量可以集中到一点）。** 令 $\nu_N(dx)=K_N(x)m(dx)$。用系数判别证明 $\nu_N\Rightarrow\delta_0$，并求 $\|\nu_N-\delta_0\|_{\mathrm{TV}}$。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（平均读数与当日读数）。** 令 $\theta/(2\pi)$ 无理。证明平均律 $\frac1n\sum_{j=0}^{n-1}\delta_{j\theta}$ 弱收敛到 $m$，并展示为什么逐日点质量 $\delta_{n\theta}$ 没有同一弱极限。

</div>
