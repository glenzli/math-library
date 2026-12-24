# 第四十八章　当分形测度真的具有 Fourier 衰减，几份分形相加何时产生平方可积密度甚至一个开区间

第三十九章展示了确定性的中三分之一 Cantor 测度：即使两个支撑相加已填满一个区间，卷积测度仍可能纯奇异，任意有限卷积幂也不能消去某些算术共振。第四十六、四十七章的随机构造却产生接近 Hausdorff 维数极限的 Fourier 衰减。本章精确说明这种衰减怎样在卷积中积累：一份测度只需要具有有限 Riesz 能量，另一份具有点态 Fourier 衰减，就可得到定量 Sobolev 光滑性。随后研究多份 Salem 测度相加的正体积和内点阈值。

## 48.1 从距离核到频率积分的精确常数

在 $\mathbb R^d$（$d\ge1$）取 Fourier 约定

$$
 \widehat\mu(\xi)=\int_{\mathbb R^d}e^{-2\pi i\langle x,\xi\rangle}\,d\mu(x).
$$

这里 $\mu$ 为有限非负 Borel 测度。对 $0<t<d$，定义 Riesz 能量

$$
 I_t(\mu)=\iint |x-y|^{-t}\,d\mu(x)d\mu(y)
$$

（允许正无穷，核在对角取正无穷）。第 47 章用了直线上的 Fourier 能量公式，本节给出任意维的同一证明及常数。对 $x\ne0$ 由 Gamma 积分有

$$
 |x|^{-t}
 =\frac{\pi^{t/2}}{\Gamma(t/2)}
   \int_0^\infty a^{t/2-1}e^{-\pi a|x|^2}\,da.
$$

在 $x=0$ 时右边也发散。高斯函数的 Fourier 变换与反演给

$$
 \iint e^{-\pi a|x-y|^2}\,d\mu(x)d\mu(y)
 =a^{-d/2}\int_{\mathbb R^d} e^{-\pi|\xi|^2/a}
                                    |\widehat\mu(\xi)|^2\,d\xi.
$$

Fubini 在固定 $a>0$ 有绝对收敛，因为 $\mu$ 有限且频率高斯可积；其余积分均为非负，故允许使用 Tonelli。对 $\xi\ne0$ 积分 $a$（代换 $b=\pi|\xi|^2/a$），得

$$
 \boxed{
 I_t(\mu)=c_{d,t}\int_{\mathbb R^d}
           |\widehat\mu(\xi)|^2|\xi|^{t-d}\,d\xi,\qquad
 c_{d,t}=\pi^{t-d/2}\frac{\Gamma((d-t)/2)}{\Gamma(t/2)}.}
 \tag{48.1}
$$

等式在扩展非负实数中成立；频率原点的被积值可任意改为合适代表，因为单点是 Lebesgue 零测集。特别若 $I_t(\mu)<\infty$，该带负幂权的平方积分有限；这比没有额外规则的点态 Fourier 估计弱得多。

## 48.2 一份测度具有频率衰减，另一份具有能量估计

设 $\mu,\nu$ 为有限非负紧支撑测度。卷积通过 $\int\phi\,d(\mu*\nu)=\iint\phi(x+y)d\mu(x)d\nu(y)$ 定义，Fubini 给

$$
 \widehat{\mu*\nu}(\xi)=\widehat\mu(\xi)\widehat\nu(\xi).
 \tag{48.2}
$$

若一个有限测度 $\eta$ 的 Fourier 变换属于 $L^2(\mathbb R^d)$，则它有平方可积密度：由 Plancherel 取逆 Fourier 的 $L^2$ 函数 $h$，对任意 Schwartz 测试，利用 Fourier 反演及测度有限性即可验证 $\int\phi\,d\eta=\int h\phi\,dx$。因此测度和该分布相同，密度非负（若 $\eta$ 非负），且若 $\eta$ 有紧支撑则 $h$ 也几乎处处支撑在该紧集上。进一步，定义 Sobolev 范数

$$
 \|h\|_{H^\sigma}^2=\int_{\mathbb R^d}
                          (1+|\xi|^2)^\sigma|\widehat h(\xi)|^2\,d\xi .
$$

此处使用不含 $4\pi^2$ 的等价范数约定。

**定理 48.1（能量与 Fourier 衰减的卷积平滑）。** 假设 $0<t<d$、$I_t(\mu)<\infty$，并且对于某个 $s>0$，

$$
 |\widehat\nu(\xi)|\le C(1+|\xi|)^{-s/2}
 \quad(\xi\in\mathbb R^d).
 \tag{48.3}
$$

若 $\sigma\ge0$ 且 $s+t\ge d+2\sigma$，则 $\mu*\nu$ 有 $H^\sigma$ 密度 $h$，且

$$
 \|h\|_{H^\sigma}^2\le C_1\bigl(\mu(\mathbb R^d)^2\nu(\mathbb R^d)^2+
                                                   C^2 I_t(\mu)\bigr),
 \tag{48.4}
$$

其中 $C_1$ 仅依赖 $d,t,\sigma$（衰减常数体现为显式的 $C$）。

**证明。** 在 $|\xi|\le1$，两 Fourier 变换由各自总质量控制，故带权平方积分有限并满足相应项的界。在 $|\xi|\ge1$，(48.2)–(48.3) 给

$$
 (1+|\xi|^2)^\sigma|\widehat{\mu*\nu}(\xi)|^2
 \le 2^\sigma C^2|\widehat\mu(\xi)|^2|\xi|^{2\sigma-s}
 \le 2^\sigma C^2|\widehat\mu(\xi)|^2|\xi|^{t-d}.
$$

最后一步正是 $2\sigma-s\le t-d$。由 (48.1) 可积，因 $\sigma\ge0$，无权积分也有限；以前述 Plancherel 论证得到密度，且带权估计恰证明 (48.4)。证毕。

注意这里包括端点 $s+t=d+2\sigma$，前提是确有指数 $s$ 的逐频率估计与指数 $t$ 的有限能量；若只知道 Fourier 维数或 Hausdorff 维数的上确界等于相应数值，未必能在端点取到这样的同一测度或该指数。第四十七章的随机集临界能量发散，尤其说明不能随意把严格低于维数的结果变成端点结果。

## 48.3 从密度正质量到 Minkowski 和的正体积

若 $\mu,\nu$ 分别为好于零的有限正测度，支撑为紧集 $A,B$，则卷积支撑恰为 $A+B=\{x+y:x\in A,y\in B\}$。一方面若 $z\notin A+B$，由于该和集紧，有一个邻域不与之交，卷积在那里为零。另一方面若 $z=x+y$ 且 $x\in A,y\in B$，任意小邻域 $B(z,\varepsilon)$ 包含 $B(x,\varepsilon/2)+B(y,\varepsilon/2)$，其卷积质量至少是两原邻域质量的积，严格正（例如使用严格半径的开球）。因此 $z$ 属卷积支撑。

若定理 48.1 成立且 $\mu,\nu$ 为概率测度，密度 $h$ 的总积分是一，Cauchy–Schwarz 给

$$
 1=\int_{A+B}h
      \le |A+B|^{1/2}\|h\|_{L^2},
 \qquad
 \boxed{|A+B|\ge\|h\|_{L^2}^{-2}>0.}
 \tag{48.5}
$$

更一般地，如果已知 $h\in H^\sigma$、$\sigma>d/2$，就可用 Cauchy–Schwarz 在 Fourier 侧证明 $\widehat h\in L^1$：

$$
 \int|\widehat h|
 \le\left(\int(1+|\xi|^2)^{-\sigma}d\xi\right)^{1/2}
                          \|h\|_{H^\sigma}<\infty.
$$

Fourier 反演的连续代表因此存在。任何连续密度代表在处处严格非负：若某点为负，连续性会造成一个负质量邻域，矛盾。又总积分正，必有一点函数值严格正，从而在某个小开球内严格正。该开球每个点都属于密度测度的支撑，也就是 $A+B$。这说明产生正体积和产生开球需要区分：前者仅有 $L^2$ 即可推出，后者可由连续密度推出。

## 48.4 多重 Salem 卷积的两个严格阈值

现在取 $k\ge1$ 份概率测度 $\mu_i$，紧支撑 $A_i\subset\mathbb R^d$，且各自具有 Fourier 衰减

$$
 |\widehat\mu_i(\xi)|\le C_i(1+|\xi|)^{-s_i/2},
 \qquad s_i>0 .
$$

对 $\eta=\mu_1*\cdots*\mu_k$，式 (48.2) 的迭代给

$$
 |\widehat\eta(\xi)|\le \left(\prod_i C_i\right)
                       (1+|\xi|)^{-(s_1+\cdots+s_k)/2}.
 \tag{48.6}
$$

令 $S=s_1+\cdots+s_k$。极坐标积分直接给以下充分条件：

- 若 $S>d+2\sigma$（$\sigma\ge0$），则 $\eta$ 有 $H^\sigma$ 密度；特别 $S>d$ 时和集 $A_1+\cdots+A_k$ 有正 Lebesgue 体积。
- 若 $S>2d$，则 $\widehat\eta\in L^1$（此时衰减指数 $S/2>d$），故卷积有连续密度，和集包含一个非空开球。

确实高频处带权平方积分被 $\int_1^\infty r^{d-1+2\sigma-S}dr$ 控制，绝对 Fourier 积分被 $\int_1^\infty r^{d-1-S/2}dr$ 控制。低频处测度有限给有界性。等号指数在纯幂估计下只给对数发散的上界积分，不能用本证明得出有限性；已有额外对数衰减或更细积分信息时，端点仍可能成立。这些是充分条件，不是任意支撑的必要条件。

这里不要求各测度来自彼此独立的随机实验，甚至可以是同一测度的多次卷积。若同一紧集 $A$ 存在概率测度 $\mu$ 具有任意严格低于 $\delta$ 的 Fourier 衰减（可每个严格指数重新选测度，或者同一测度满足这些估计），则当 $k\delta>d$，$k$ 重和集 $kA$ 有正体积；当 $k\delta>2d$，$kA$ 包含开球。证明只须选取一个严格低于 $\delta$ 但仍满足对应严格不等式的指数，并重复同一份测度卷积。

## 48.5 随机 Cantor 集与确定性算术共振的对比

对第四十六章的 $b$ 进随机区间树模型，保留率 $p\in(1/b,1)$，存活时几乎处处得到概率鞅归一化测度，其支持集 Hausdorff 维数为 $\delta=\log_b(bp)\in(0,1)$；对任意 $s<\delta$ 满足 (48.3) 的一维衰减（该结论允许样本依赖的常数）。因此取 $k$ 个完全相同或不同的存活样本 $A_1,\ldots,A_k$，它们各有维数 $\delta_i$，在所有相关 Fourier 结论同时成立的事件上：

$$
 \begin{cases}
 \sum_i\delta_i>1 &\Longrightarrow
                |A_1+\cdots+A_k|>0,\\
 \sum_i\delta_i>2 &\Longrightarrow
                A_1+\cdots+A_k\text{ 包含非空开区间}.
 \end{cases}
 \tag{48.7}
$$

因为只涉及有限多个样本及选择的严格指数，概率一事件的交仍概率一；若不同样本构造彼此独立，其联合存活事件有正概率（独立性只在这个概率问题中可能有用），在确定性卷积比较本身没有乘概率的步骤。对于同一随机集反复相加，只选定一份存活样本就能应用。

这与第三十九章的中三分之一 Cantor 概率测度形成对照。后者的任意有限卷积幂都保持非衰减 Fourier 频率序列，并可能纯奇异，即使支撑和集已填满区间。随机模型的结论是 Fourier 衰减导致的测度光滑性，而不仅是覆盖数相加导致的集合维数变化；将维数较大直接当作 Fourier 衰减充分条件，正是确定性算术共振反例所否定的推断。

## 习题

<div data-mb-exercise="ch48-ex01">

**练习 48.1。** 在 $d=2$ 时，若 $I_{6/5}(\mu)<\infty$ 且另一测度 $\nu$ 具有 $s=1$ 的 Fourier 衰减指数，定理 48.1 最强可直接保证到哪个 $H^\sigma$？

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2。** 一维随机 Salem 集在存活时维数为 $0.37$。按本章严格阈值，多少重同一集合的和必有正长度，多少重必包含开区间？

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3。** 在 $d=1$ 的四份测度分别具有实际衰减指数 $1/2,1/4,3/4,2/3$ 时，求其卷积可直接得到的 $H^\sigma$ 范围，并说明是否有连续密度。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4。** 对概率测度 $\eta=\mu*\nu$，若已知它的密度 $h$ 满足 $\|h\|_2\le 3$ 且原支撑紧，求和集 Lebesgue 测度的下界。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5。** 假设一份卷积测度满足高频估计

$$
 |\widehat\eta(\xi)|\le C|\xi|^{-d/2}(\log|\xi|)^{-\gamma}
 \quad(|\xi|\ge3).
$$

判定哪些 $\gamma$ 使这个估计直接给出平方可积密度。解释纯幂端点为什么不足以由该积分证明。

</div>

[查看本章题解](SOLUTIONS.md#第四十八章)
