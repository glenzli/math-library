# 第三十五章　移动或放松一个热陷阱，怎样在规定时间里少做无用功

一群与热浴接触的微粒，位置总在涨落，却可以借助一个可移动、可调刚度的谐势把它们集中在中间。现在要求在规定时间内把粒子群移到另一个位置并换一个宽度：是逐步移动陷阱，还是先让分布松开再追上去？只拿初态和末态的平衡自由能比较，无法区分这些操作。本章从过阻尼扩散的概率流把不可逆功单独拆出来，得到一个精确的有限时间最优化问题。对于高斯态，需要沿直线走的是「均值和标准差」，不是陷阱中心和刚度，也不是「均值和方差」。

## 35.1　强制改变势能，不等于瞬间改变分布

取恒温热浴的能量尺度 $\vartheta=k_BT>0$、摩擦系数 $\zeta>0$，令 $D=\vartheta/\zeta$。一维谐势写成
$$
 U(x,t)=\frac{\kappa(t)}2 x^2-b(t)x+c(t),\qquad
 dX_t=\frac{b(t)-\kappa(t)X_t}{\zeta}\,dt+\sqrt{2D}\,dB_t .
 \tag{35.1}
$$
独立控制二次系数 $\kappa$ 和恒定力 $b$。若 $\kappa>0$，势的中心为 $b/\kappa$；但在 $\kappa=0$ 时应直接用 $b$，而非给「中心」一个发散的数。设控制在给定有限时间内有界、分段光滑，允许在端点瞬间切换。若允许 $\kappa<0$，过程中一时无平衡态，但受有界线性系数驱动的扩散在有限区间仍然有良好的解；初、末平衡态的刚度仍取正。

令 $p(x,t)$ 为归一化密度。将 Fokker–Planck 方程写成守恒式
$$
 \partial_t p=-\partial_x(pv),\qquad
 v(x,t)=-\frac{1}{\zeta}\,\partial_x[U(x,t)+\vartheta\log p(x,t)].
 \tag{35.2}
$$
$v$ 是概率流除以密度，不是单条受布朗噪声驱动的轨迹的瞬时速度。定义分布自由能
$$
 \mathcal F[p,U]=\int_{\mathbb R}\big[Up+\vartheta p\log p\big]\,dx.
$$
$\,p\log p$ 采用同一位置单位；变动参考常数只给所有归一化态加同一常数，不影响自由能差。

**命题 35.1（功减自由能差是概率流的耗散）。** 在固定热浴温度下，定义平均外部功 $\mathcal W$ 为各连续段 $\int\!\!\int p\,\partial_t U\,dx\,dt$ 与各次势切换的 $\int p\,\Delta U\,dx$ 之和。若分布光滑衰减（以下高斯态满足），则
$$
 \mathcal W-\Delta\mathcal F
 =\zeta\int_0^\tau\int_{\mathbb R}p(x,t)v(x,t)^2\,dx\,dt .
 \tag{35.3}
$$

**证明。** 连续控制区间内，由归一化可略去 $\int\vartheta\partial_t p$。接着用 (35.2) 分部积分，
$$
 \frac{d\mathcal F}{dt}
 =\int p\,\partial_t U\,dx
   +\int p v\,\partial_x(U+\vartheta\log p)\,dx
 =\dot{\mathcal W}-\zeta\int p v^2\,dx .
$$
瞬间跳变只改变势，分布没有时间演化，故 $\mathcal F$ 同时跳 $\int p\,\Delta U\,dx$，等于该步的功。在整个过程积分后这些跳变配对抵消，即得 (35.3)。若两端均在各自势的平衡分布，$\Delta\mathcal F$ 就是相应的平衡自由能差。$\square$

这说明势的瞬间切换可以做功，即使它没有自己产生一段连续的耗散积分。忽略端点的功再直接和同一个 $\Delta\mathcal F$ 比较，会错误地给出负耗散。

## 35.2　高斯概率流只需均值与标准差

从方差严格为正的高斯分布开始，(35.1) 保持高斯性，因为显式解是初值的仿射项和独立的确定性核 Brown 积分之和。令 $m$ 为均值、$s=\sigma^2$ 为方差、$\sigma>0$ 为标准差。对 (35.1) 作一阶及二阶矩计算，得
$$
 \dot m=\frac{b-\kappa m}{\zeta},\qquad
 \dot s=2D-\frac{2\kappa}{\zeta}s,\qquad
 \dot\sigma=\frac{D}{\sigma}-\frac{\kappa}{\zeta}\sigma.
 \tag{35.4}
$$
由于 $-\partial_x\log p=(x-m)/\sigma^2$，概率流速度为
$$
 v(x,t)=\dot m+\frac{\dot\sigma}{\sigma}(x-m).
 \tag{35.5}
$$
分布下 $(x-m)$ 的均值为零，方差为 $\sigma^2$；于是 (35.3) 的积分简化为
$$
 \mathcal W_{\mathrm{irr}}:=\mathcal W-\Delta\mathcal F
   =\zeta\int_0^\tau(\dot m^2+\dot\sigma^2)\,dt .
 \tag{35.6}
$$
对一条正标准差、分段光滑的目标路径，反向求控制为
$$
 \kappa(t)=\zeta\left(\frac{D}{\sigma^2}-\frac{\dot\sigma}{\sigma}\right),
 \qquad b(t)=\zeta\dot m+\kappa(t)m .
 \tag{35.7}
$$
这把热力学问题化成了对两条实函数的控制问题，没有近静态展开。

## 35.3　结论是均值和标准差匀速，不是把旋钮匀速转完

**定理 35.2（不限制刚度符号时的最小不可逆功）。** 给定时长 $\tau>0$ 和高斯端点 $(m_0,\sigma_0)$、$(m_1,\sigma_1)$（$\sigma_j>0$）。若 $\kappa,b$ 可按 (35.7) 选取且允许端点切换，则
$$
 \min \mathcal W_{\mathrm{irr}}
 =\frac{\zeta}{\tau}\big[(m_1-m_0)^2+(\sigma_1-\sigma_0)^2\big].
 \tag{35.8}
$$
唯一最优的分布路径是 $m$、$\sigma$ 分别在端点间匀速插值。

**证明。** 对任意绝对连续的 $r$，
$\int_0^\tau \dot r^2\,dt\ge (\int_0^\tau\dot r\,dt)^2/\tau$，当且仅当 $\dot r$ 几乎处处恒定时取等。对 $m$ 和 $\sigma$ 分别应用，得到下界和唯一等号路径。插值的标准差始终正，(35.7) 产生有限的分段光滑控制，故最小值可达。要让端点的高斯是平衡态，只需就在端点将控制分别设为 $\kappa_j=\vartheta/\sigma_j^2,\ b_j=\kappa_j m_j$。分布连续，控制可以跳。$\square$

例如仅移动分布中心而保持标准差不动，(35.7) 要求刚度不变，且陷阱中心要比当前分布中心先走出一个偏移 $\zeta\dot m/\kappa$。所以最佳方案一般不是让陷阱中心在两端之间光滑匀速，起步和收尾反而是两次切换。[Schmiedl 与 Seifert（2007）](https://doi.org/10.1103/PhysRevLett.98.108301)研究了有限时间谐阱过程中的这类端点跳变；概率搬运的更一般形式可参看 [Aurell、Mejía-Monasterio 与 Muratore-Ginanneschi（2011）](https://doi.org/10.1103/PhysRevLett.106.250601)。下一章将保留一个实验设备经常有的限制：刚度只可降到零，不可反转。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　固定正刚度时均值与方差怎么回到平衡。** 令 $\kappa>0,b$ 恒定，解 (35.4) 的 $m(t),s(t)$。两种弛豫时间是否相同？

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　在切换中密度还来不及变。** 对高斯分布写出 $\mathcal F[p,U]$ 的显式式子。瞬间令 $(\kappa,b,c)$ 发生有限跳变，求这一步外部功，核对它等于该步自由能的变化，且不能把分布替换成新势的平衡态。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　为什么移动的势中心要提前一点。** 保持 $\sigma$ 固定，把均值从 $0$ 移到 $L$，规定时间 $\tau$。写出最优控制的 $\kappa$、$b$ 和两端势中心的跳幅，并求不可逆功。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　高斯匀速路径为什么也像最优搬运。** 设 $X_0,X_1$ 的边缘分别是题设的两个高斯，不限制耦合。求 $\inf\mathbb E(X_1-X_0)^2$，给出取等的显式耦合，并说明将同一对样本做匀速插值时，所得高斯路径与定理 35.2 的关系。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　若不许端点跳变，原最小值还可达吗。** 要求控制连续且两端势各自与端点密度处于平衡。在端点不同的情形，证明 (35.8) 不能取等；在本章仍允许刚度为负的情况下，构造连续控制序列说明 (35.8) 仍是下确界。

</div>

[查看习题解答](SOLUTIONS.md#第三十五章)
