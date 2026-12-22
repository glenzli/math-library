# 第七章　切球、余切球与 Finsler 体积

同一条 Finsler 尺子有两个自然的单位球：切空间里的单位速度，和余切空间里的单位线性读数。在黎曼几何里，从哪一个开始，最后都得到 $\sqrt{\det g}\,|dx^1\cdots dx^n|$。但加上一形式以后，余切球可以只是平移，切球却要膨大甚至偏向一边。两种体积于是给出不同的答案。

## 7.1 两套坐标无关的体积密度

设 $F$ 是 $n$ 维光滑流形上的强凸 Finsler 度量，$n\ge1$。沿用第四章的定向对偶，不在读数 $p(v)$ 外加绝对值。固定 $x$，记
$$
K_x=\{v\in T_xM:F_x(v)\le1\},\qquad
K_x^\circ=\{p\in T_x^*M:F_x^*(p)\le1\}.
$$
它们都是含原点为内点的紧凸体。在局部坐标中用切向量的分量 $v^i$ 和协向量的分量 $p_i$ 分别量 Lebesgue 体积，记作 $\operatorname{vol}_v$ 和 $\operatorname{vol}_p$。令 $\omega_n$ 为 $\mathbb R^n$ 欧氏单位球的体积。

**定义 7.1（Busemann–Hausdorff 和 Holmes–Thompson 密度）。** 在坐标中分别写作
$$
\begin{aligned}
d\mu_{\mathrm{BH},F}
 &=\frac{\omega_n}{\operatorname{vol}_v(K_x)}\,|dx^1\cdots dx^n|,\\
d\mu_{\mathrm{HT},F}
 &=\frac{\operatorname{vol}_p(K_x^\circ)}{\omega_n}\,|dx^1\cdots dx^n|.
\end{aligned}
\tag{7.1}
$$
第一式是在每个切空间中把单位速度球归一成欧氏单位球体积；第二式则用单位协向量球的体积给底空间赋权。绝对符号表示密度，不要求先在 $M$ 上选定向。

**命题 7.2（两式都定义了正的光滑密度）。** 定义（7.1）与选用的坐标无关；对黎曼范数，两种密度等于黎曼体积密度。

**证明。** 在同一底点更换坐标，令 $A$ 为坐标变换的 Jacobian 矩阵。若切向量分量变成 $Av$，则为保住配对，协向量分量变成 $A^{-\mathsf T}p$。因此切球体积变成原来的 $|\det A|$ 倍，余切球体积变成原来的 $|\det A|^{-1}$ 倍。这使两式的系数都乘 $|\det A|^{-1}$，正好抵消底空间坐标密度的变化。

在坐标纤维取欧氏单位球面，用极坐标积分，
$$
\operatorname{vol}_v(K_x)=\frac1n\int_{\mathbb S^{n-1}}F_x(\theta)^{-n}\,dS(\theta).
\tag{7.2}
$$
其余切版本以 $F_x^*$ 替换 $F_x$。$F_x$ 和 $F_x^*$ 在删零处光滑，第二个事实来自第四章的 Legendre 对偶；在局部紧底集和单位球面的乘积上，它们有正的统一下界。因此可以逐次对积分求底点的导数，两种密度都正且光滑。一维用单位球面两点的求和，仍是同一公式。

若 $\alpha_x(v)^2=v^{\mathsf T}G_xv$，其中 $G_x$ 正定，则切球是将欧氏球施以 $G_x^{-1/2}$ 的像，体积为 $\omega_n/\sqrt{\det G_x}$。其对偶范数平方为 $p^{\mathsf T}G_x^{-1}p$，所以余切球体积为 $\omega_n\sqrt{\det G_x}$。代入（7.1）即得所称黎曼体积。两种定义及其几何意义见 [Álvarez Paiva 与 Thompson, *Volumes on Normed and Finsler Spaces*](https://www.cambridge.org/core/books/abs/sampler-of-riemannfinsler-geometry/volumes-on-normed-and-finsler-spaces/2D6DBE0774BF226ACD015BD558FE6509)。

**命题 7.3（用 Legendre 映射从切球积分）。** 令 $E_x=F_x^2/2$，在同一坐标纤维中记 $\mathcal G_x(v)=D_v^2 E_x(v)$。则
$$
\operatorname{vol}_p(K_x^\circ)
=\int_{K_x}\det \mathcal G_x(v)\,dv .
\tag{7.3}
$$
原点处的函数值不影响积分。

**证明。** 定理 4.4 给出 $F_x^*(\mathcal L_x(v))=F_x(v)$，所以 $\mathcal L_x$ 将切球映为余切球。去掉原点以后，这个映射是光滑微分同胚，且其 Jacobian 矩阵恰为 $\mathcal G_x(v)$。由正定性，行列式为正；用换元公式即可。也可先在 $F_x(v)>\varepsilon$ 的区域换元，再令 $\varepsilon\downarrow0$；由 $H_x$ 的零次齐次性与单位球面上的有界性，删掉的部分不贡献极限。

## 7.2 加上线性项，余切球只平移

**命题 7.4（一形式导致余切球平移）。** 若 $F_1=F_0+\beta$ 且两者都是 Finsler 度量，则在每点
$$
K_{x,F_1}^\circ=\beta_x+K_{x,F_0}^\circ,\qquad
d\mu_{\mathrm{HT},F_1}=d\mu_{\mathrm{HT},F_0}.
\tag{7.4}
$$
这里不要求 $\beta$ 闭。

**证明。** 由于正齐次性，对任意协向量 $p$，条件 $F_{1,x}^*(p)\le1$ 等价于对所有向量 $v$ 成立的 $p(v)\le F_{1,x}(v)$。将 $\beta_x(v)$ 移到左边，得到 $(p-\beta_x)(v)\le F_{0,x}(v)$ 对所有 $v$ 成立，这正是 $p-\beta_x\in K_{x,F_0}^\circ$。因此余切球只发生平移，Lebesgue 体积不变，得到密度等式。用的是有方向的配对；若把 $p(v)$ 改为 $|p(v)|$，便不是这个对偶，也不能推出这里的平移。

对 Randers 度量 $F=\alpha+\beta$，命题 7.4 立即给出 $d\mu_{\mathrm{HT},F}=d\mu_\alpha$。下面算切球的变化，那里不只是平移。

## 7.3 Randers 切球是偏心椭球

**定理 7.5（两个体积的显式公式）。** 设 $F=\alpha+\beta$，令 $s(x)=\|\beta_x\|_\alpha^*<1$。则
$$
d\mu_{\mathrm{BH},F}
=\bigl(1-s(x)^2\bigr)^{(n+1)/2}\,d\mu_\alpha,\qquad
d\mu_{\mathrm{HT},F}=d\mu_\alpha.
\tag{7.5}
$$
在 Randers 这一族里，第一种密度处处不大于第二种，在某点相等当且仅当 $\beta$ 在该点为零。

**证明。** 固定底点并选 $\alpha_x$ 正交标架。在此标架内写 $\beta_x(v)=\mathbf b^{\mathsf T}v$，$s=|\mathbf b|$。先验证切球的二次不等式不会从平方中添入假解：
$$
|v|+\mathbf b^{\mathsf T}v\le1
\quad\Longleftrightarrow\quad
|v|^2\le (1-\mathbf b^{\mathsf T}v)^2 .
$$
左到右直接平方。反过来若右式成立而 $\mathbf b^{\mathsf T}v\ge1$，则 $v\ne0$ 且
$|v|\le\mathbf b^{\mathsf T}v-1<\mathbf b^{\mathsf T}v\le s|v|$，
与 $s<1$ 矛盾。因此右式确实允许取正的平方根，推出左式。

记 $P=I-\mathbf b\mathbf b^{\mathsf T}$，它的特征值沿 $\mathbf b$ 为 $1-s^2$、在垂直方向为 $1$；$\mathbf b=0$ 时 $P=I$。配方得到
$$
K_x
=\left\{v:(v+P^{-1}\mathbf b)^{\mathsf T}P(v+P^{-1}\mathbf b)
          \le\frac{1}{1-s^2}\right\},
$$
因为 $P^{-1}\mathbf b=\mathbf b/(1-s^2)$，且 $1+\mathbf b^{\mathsf T}P^{-1}\mathbf b=(1-s^2)^{-1}$。椭球由单位球先经 $P^{-1/2}/\sqrt{1-s^2}$ 再平移得到。它的体积为
$$
\omega_n\,(\det P)^{-1/2}(1-s^2)^{-n/2}
=\omega_n(1-s^2)^{-(n+1)/2}.
$$
在所选标架中，黎曼切球体积为 $\omega_n$，故切球体积相对于黎曼切球的倍率就是 $(1-s^2)^{-(n+1)/2}$，这个比值不随标架改变。按定义必须取倒数才得到 $\mu_{\mathrm{BH},F}$ 的倍率。余切的结论已由命题 7.4 得出。比较两项立即给出逐点等号条件。

还可用（7.3）对余切结论交叉核验。在正交标架中取第一轴为 $v/\alpha(v)$，写 $h=F_x(v)/\alpha_x(v)>0$，将 $\beta_x$ 在其余轴上的分量排成列向量 $b_\perp$。由于 $D_v^2\alpha$ 在第一轴为零、在其余轴为 $1/\alpha(v)$，且 $D_vF$ 的第一分量为 $h$，所以 $D_v^2 E$ 的块矩阵是
$$
\begin{pmatrix}
h^2 & h b_\perp^{\mathsf T}\\
h b_\perp & h I + b_\perp b_\perp^{\mathsf T}
\end{pmatrix}.
$$
用首行消掉左下块，右下块化为 $hI$，故行列式为 $h^{n+1}$。一维没有右下块，结果仍成立。极坐标中 $h=1+\mathbf b^{\mathsf T}\theta$，沿方向 $\theta$ 的切球半径为 $h^{-1}$。将 $h^{n+1}$ 在 $0\le r\le h^{-1}$ 对 $r^{n-1}\,dr$ 积分，得到 $h/n$；再在球面上积分，线性项因 $\theta\leftrightarrow-\theta$ 抵消，结果恰为 $\omega_n$。这一计算显示，虽然切球变大而且偏心，Legendre 体积中各方向的权重也改变了。

## 7.4 相同道路，完全不同的总量

回到第六章的 $F_x(v)=|v|+\tanh(x)v$。这里 $n=1$，所以（7.5）给出
$$
d\mu_{\mathrm{BH},F}=\bigl(1-\tanh^2 x\bigr)\,dx,\qquad
d\mu_{\mathrm{HT},F}=dx .
$$
第一种密度在整条实线上的积分是 $[\tanh x]_{-\infty}^{+\infty}=2$，第二种的积分则为 $+\infty$。两种体积使用的是同一条尺子和同一组有向测地轨迹；差异已经在每个点的速度球与协向量球中出现。体积有限不是判定完备性的替代条件，本例的完备性由前一章对参数端点的积分给出。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1（在非正交坐标里计算）。** 在平面取 $\alpha(v)=\sqrt{4(v^1)^2+9(v^2)^2}$、$\beta(v)=v^1+v^2$。写出原坐标的余切单位球和两种体积密度。再改用 $y^1=2x^1,\ y^2=3x^2$，直接重算两种密度，并与前一套坐标互相核对。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（正反向球偏心不同，体积却一样）。** 在欧氏 $\mathbb R^n$（$n\ge2$）取 $F(v)=|v|+t v^1$、$0<t<1$。分别写出以原点为底点的正向、反向距离球（半径 $R>0$）的中心和各半轴。计算两个球分别在 $\mu_{\mathrm{BH},F}$ 与 $\mu_{\mathrm{HT},F}$ 下的体积，并解释「反向球」用的是哪一个方向的距离。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（从球相似与反射直接核验）。** 对一般强凸 $F$ 和光滑函数 $f$，令 $\widetilde F_x(v)=e^{f(x)}F_x(v)$。不用 Randers 公式，证明两种密度都按 $e^{nf(x)}$ 缩放。另证明把 $F$ 换成反向度量 $F^{\mathrm{rev}}$ 不改两种密度，即使同一条带朝向的路径在两种度量下的长度并不相同。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（三维条带上的有限体积）。** 在 $M=\mathbb R\times(0,1)^2$ 上取欧氏 $\alpha$、$\beta=\tanh(x^1)dx^1$。求 $[-R,R]\times(0,1)^2$（$R>0$）的两种体积，再求 $R\to\infty$ 的极限。在积分结果中保留维数对指数的影响，不可直接套用一维例的数值。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（微小一形式带来的体积差是二阶效应）。** 设可测区域 $U$ 的黎曼体积有限，且光滑一形式 $\beta$ 在 $U$ 上的对偶范数有界。对使 $F_\varepsilon=\alpha+\varepsilon\beta$ 在 $U$ 的邻域内成为 Randers 度量的小 $\varepsilon$，证明
$$
\mu_{\mathrm{HT},F_\varepsilon}(U)-\mu_{\mathrm{BH},F_\varepsilon}(U)
=\frac{n+1}{2}\varepsilon^2\int_U(\|\beta_x\|_\alpha^*)^2\,d\mu_\alpha(x)
  +O(\varepsilon^4).
$$
给出余项常数所依赖的量，并说明什么时候二阶系数为正。

</div>
