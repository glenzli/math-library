# 第二百七十五章　最大割与 Goemans–Williamson 舍入：半正定松弛为什么能给出约八成八的最优值保证？

将图的顶点分成两组，希望尽可能多的边跨越这两组，就是最大割问题。独立随机选择每个顶点的组别，平均能割开一半的边，但没有利用图内部的相互制约关系。半正定松弛把二元组别改成单位向量，使边的目标转化为夹角余弦函数。用同一个高斯超平面重新将这些向量划分成两类后，每条边被割开的概率是其夹角占半圆的比例；比较这两个函数，就能严格得到一个与顶点数、边数、具体图都无关的近似比。

## 275.1 最大割的符号表达与向量松弛

设 $G=(V,E)$ 为有限无向简单图，每条边权 $w_{uv}\ge0$。用 $s_v\in\{-1,1\}$ 表示点 $v$ 属于哪一侧。一条边跨割的指示值为 $(1-s_us_v)/2$，因此最大割值
$$
 \operatorname{MC}(G)=\max_{s\in\{-1,1\}^{V}}
 \sum_{uv\in E}w_{uv}\frac{1-s_us_v}{2}.
$$
不要求两侧等大，空侧也是允许的。

以单位向量 $u_v$ 代替符号，形成向量松弛
$$
 \operatorname{SDP}(G)=\max_{\|u_v\|=1}
 \sum_{uv\in E}w_{uv}\frac{1-\langle u_u,u_v\rangle}{2}.
 \tag{275.1}
$$
可等价写成以 Gram 矩阵 $X$ 为变量、$X\succeq0,X_{vv}=1$ 的半正定规划。单位向量可以限定在维数至多 $|V|$ 的空间；Gram 可行集闭且各元素绝对值不超过一，因此最优值存在。任何符号划分都对应秩一的合法 Gram 矩阵，于是
$$
 \operatorname{MC}(G)\le\operatorname{SDP}(G).
$$
我们的目标是把一个向量解还原成具有统一比例保证的割，而不是直接假设半正定最优矩阵已经秩一。

## 275.2 超平面舍入把每条边的贡献变成角度

对任意合法单位向量解，取同一个标准高斯向量 $g$，令 $s_v=\operatorname{sgn}\langle g,u_v\rangle$。对边 $uv$，写 $\theta_{uv}=\arccos\langle u_u,u_v\rangle\in[0,\pi]$。由[第 273 章的高斯超平面相关公式](273_gaussian_hyperplane_rounding_and_psd_quadratic_forms.md)，这条边被割开的概率恰为 $\theta_{uv}/\pi$。

因此随机割的期望权重与当前半正定目标分别为
$$
 \mathbb E W=\sum_{uv\in E}w_{uv}\frac{\theta_{uv}}\pi,
 \qquad
 V=\sum_{uv\in E}w_{uv}\frac{1-\cos\theta_{uv}}2 .
$$
定义常数
$$
 \alpha_{\mathrm{GW}}=
 \inf_{0<\theta\le\pi}\frac{2\theta}{\pi(1-\cos\theta)} .
 \tag{275.2}
$$
对每条边，有 $\theta_{uv}/\pi\ge\alpha_{\mathrm{GW}}(1-\cos\theta_{uv})/2$，角度零的边两边均为零。因为边权非负，乘权后相加仍保持不等式，因此
$$
 \mathbb E W\ge\alpha_{\mathrm{GW}}V.
 \tag{275.3}
$$
这一步不要求各条边被割开的事件独立，只需要期望可线性相加；所有边均由同一个顶点划分产生。

## 275.3 近似常数为何出现在某个中间角度？

令
$$
 f(\theta)=\frac{2\theta}{\pi(1-\cos\theta)},\quad0<\theta\le\pi.
$$
有 $f(\pi)=1$，而 $\theta\downarrow0$ 时 $1-\cos\theta\sim\theta^2/2$，所以 $f(\theta)\to\infty$。因此最小值在正角度处取得。对 $0<\theta<\pi$ 求导，其符号由分子
$$
 1-\cos\theta-\theta\sin\theta
 =2\sin(\theta/2)\cos(\theta/2)
 \big(\tan(\theta/2)-\theta\big)
$$
决定。前两个三角因子均为正。记 $h(\theta)=\tan(\theta/2)-\theta$，则
$$
 h'(\theta)=\tfrac12\sec^2(\theta/2)-1.
$$
$h'$ 在 $(0,\pi/2)$ 为负，在 $(\pi/2,\pi)$ 为正，因为 $\cos(\theta/2)$ 随角度递减。又 $h(0)=0$，$h(\pi/2)=1-\pi/2<0$、$\lim_{\theta\uparrow\pi}h(\theta)=+\infty$。故存在唯一的 $\theta_*\in(\pi/2,\pi)$ 使
$$
 \tan(\theta_*/2)=\theta_*.
 \tag{275.4}
$$
函数 $f$ 在此点之前递减、之后递增，所以
$$
 \alpha_{\mathrm{GW}}=\frac{2\theta_*}{\pi(1-\cos\theta_*)}.
$$
对式 (275.4) 在 $(\pi/2,\pi)$ 上作二分求根，数值上得到 $\theta_*\approx2.3311224$ 弧度、$\alpha_{\mathrm{GW}}\approx0.8785672$。这些小数是数值近似，严格的界由式 (275.2)、(275.4) 精确定义。最差的单边局部近似比出现在夹角约 $133.56$ 度的位置，而不是在两个向量相同或相反时。

## 275.4 最大割的向量舍入定理

**定理（Goemans–Williamson 近似保证）。** 对任意上述非负边权图，成立
$$
 \alpha_{\mathrm{GW}}\operatorname{SDP}(G)
 \le\operatorname{MC}(G)\le\operatorname{SDP}(G).
 \tag{275.5}
$$
并且对一个半正定最优解执行一次共同高斯超平面随机舍入，所得合法割的期望至少为 $\alpha_{\mathrm{GW}}\operatorname{MC}(G)$。

**证明。** 上界来自秩一 Gram 矩阵是合法向量松弛。取达到 $\operatorname{SDP}(G)$ 的解，用式 (275.3)，得到随机合法割权重期望至少为 $\alpha_{\mathrm{GW}}\operatorname{SDP}(G)$。由于每个舍入结果都是普通割，其权重至多 $\operatorname{MC}(G)$，故最大割至少为该期望，给 (275.5) 的左界。又由上界，舍入的期望也至少为 $\alpha_{\mathrm{GW}}\operatorname{MC}(G)$。证毕。

这是关于期望的保证，而不是说每次随机舍入必然获得同样比例。若只得到目标值为 $V$ 的可行近似半正定解，式 (275.3) 仍给 $\alpha_{\mathrm{GW}}V$ 的期望下界，只是需要另行控制 $V$ 距最优值差多少。

举例来说，单位边权三角形的三个单位向量间隔 $120$ 度，向量目标为 $3(1+1/2)/2=9/4$。另一方面，三个点的普通割权重最多为二；任意三个单位向量之和的平方非负给 $\sum_{i<j}\langle u_i,u_j\rangle\ge-3/2$，所以半正定值至多 $9/4$，这个向量构造恰达到它。每条边在舍入时被割开的概率为 $2/3$，期望割权重为二，达到离散最大值，仍然存在严格的半正定松弛差距。

## 习题

<div data-mb-exercise="ch275-ex01">

对只有一条权重为 $w>0$ 的边的图，计算最大割、半正定松弛及两端向量反向时的舍入期望。核对近似保证。

</div>

<div data-mb-exercise="ch275-ex02">

若两端单位向量的夹角为 $\pi/2,2\pi/3,\pi$，分别计算边被割开的概率与半正定目标贡献（取边权一），并求二者的比值。

</div>

<div data-mb-exercise="ch275-ex03">

从函数 $f(\theta)=2\theta/[\pi(1-\cos\theta)]$ 求导，证明其极小值满足式 (275.4)，并解释该解为何唯一。利用二分法给出一个足够说明近似比数值的求根区间。

</div>

<div data-mb-exercise="ch275-ex04">

用三个单位向量之和的平方范数证明三角形的向量目标不超过 $9/4$。给出取得等号的构造，并和最大割的精确值比较。

</div>

<div data-mb-exercise="ch275-ex05">

解释为什么在式 (275.3) 中必须要求边权非负。如果只有每条边的未乘权局部不等式，当某些边权为负时，哪一步不能再保证？

</div>
