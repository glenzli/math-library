# 第一章　通量阈值降一半，为什么不会只多看见一半天体

设想两次观察覆盖同一片天区，第二次能记录更微弱的光。离观察者较远的天体因此有机会进入目录，明亮天体新增的可探测空间尤其大。要算有多少天体被选中，需要把每种光度对应的最远距离换成体积，再按总体的光度分布加总。若巡天的空间边界先于通量所允许的最远距离，计数的幂律就会转折。

## 1.1　由通量阈值计算可见体积

考虑静态三维欧氏模型。观察者在原点，天区的立体角为 $\Delta\Omega\in(0,4\pi]$，径向范围为 $0<r\le R$，其中 $R\in(0,\infty]$。选定一个波段，设天体在该波段的各向同性光度为 $L>0$，单位为瓦。无消光、无测量误差，输入模型是半径为 $r$ 的球面均分发射功率，所以通量为

$$
f(L,r)=\frac{L}{4\pi r^2},
$$

单位为 $\mathrm{W\,m^{-2}}$。给定阈值 $f_{\mathrm{lim}}>0$，该天区及距离范围内，所有达到 $f(L,r)\ge f_{\mathrm{lim}}$ 的天体进入目录。原点作为零体积点排除在模型外。

达到阈值的最远距离和对应可见体积为

$$
r_{\max}(L;f_{\mathrm{lim}})=
\left(\frac{L}{4\pi f_{\mathrm{lim}}}\right)^{1/2},\qquad
V_{\max}(L;f_{\mathrm{lim}},R)=
\frac{\Delta\Omega}{3}\min\{R,r_{\max}(L;f_{\mathrm{lim}})\}^3 .
\tag{1.1}
$$

第一式来自通量不等式。第二式是把 $\Delta\Omega\,r^2\,\mathrm dr$ 从 $0$ 积到两种边界中较小的半径。当 $R=\infty$ 时，最小值就是 $r_{\max}$。一个普遍用处是，若光度加倍而阈值不变，未受空间边界限制的可见半径乘 $\sqrt2$，可见体积乘 $2^{3/2}$。

## 1.2　空间均匀时的计数斜率

设天体的光度分布用每单位体积的有限非负测度 $\varphi(\mathrm dL)$ 表示。于是体积元 $\mathrm d^3x$ 内、光度落在集合 $B$ 的天体数期望为 $\varphi(B)\,\mathrm d^3x$，与位置无关。可以用这个写法容纳离散的标准烛光和连续光度。令 $\overline N(\ge f_{\mathrm{lim}};R)$ 表示目录天体数的期望。

**定理 1.1（通量限定的欧氏计数）。** 在上述假设下，

$$
\overline N(\ge f_{\mathrm{lim}};R)
=\int_{(0,\infty)} V_{\max}(L;f_{\mathrm{lim}},R)\,\varphi(\mathrm dL).
\tag{1.2}
$$

若 $R=\infty$，且 $0<\int L^{3/2}\varphi(\mathrm dL)<\infty$，则

$$
\overline N(\ge f_{\mathrm{lim}};\infty)
=A f_{\mathrm{lim}}^{-3/2},\qquad
A=\frac{\Delta\Omega}{3(4\pi)^{3/2}}\int L^{3/2}\varphi(\mathrm dL).
\tag{1.3}
$$

因此累积计数对数随阈值对数的斜率为 $-3/2$，而单位通量的微分计数为 $(3/2)A f_{\mathrm{lim}}^{-5/2}$。

**证明。** 对每个 $L$，计数的期望是把体积和光度的平均计数测度限制到选中集上。积分的被积函数非负，所以可先对 $0<r\le\min\{R,r_{\max}\}$ 积分，所得因子为 (1.1)，从而得 (1.2)。当 $R=\infty$，把 $r_{\max}^3=(L/(4\pi f_{\mathrm{lim}}))^{3/2}$ 代入，便能把 $f_{\mathrm{lim}}^{-3/2}$ 提出积分，得到 (1.3)。对累积式取对数求导或取负的阈值导数，分别得到两个斜率口径。$\square$

因此在这个无限均匀模型中，若阈值从 $f_{\mathrm{lim}}$ 降为 $f_{\mathrm{lim}}/2$，期望计数乘 $2^{3/2}$。这个数来自平方反比和三维体积，计算不要求光度为单一值。幂律所用的几何和密度条件要和斜率一起保留。[Rice 大学天文学讲义，Star Counts and the log N–log S Distribution](https://www.ruf.rice.edu/~baring/astr360/astr360_lec_011824.pdf#page=5)

**例 1.1（有限体积使斜率饱和）。** 取单一光度 $L_0$，密度为 $n_0>0$，并令 $R<\infty$。定义边界通量 $f_\star=L_0/(4\pi R^2)$，以及该区域可容纳的期望总计数 $N_R=n_0\Delta\Omega R^3/3$。由 (1.1)，

$$
\frac{\overline N(\ge f_{\mathrm{lim}};R)}{N_R}
=\begin{cases}
(f_\star/f_{\mathrm{lim}})^{3/2},& f_{\mathrm{lim}}>f_\star,\\
1,& 0<f_{\mathrm{lim}}\le f_\star .
\end{cases}
$$

例如在合成单位中取 $R=2$、$L_0/(4\pi)=1$。阈值为 $1$ 时，只包含区域期望总数的 $1/8$；阈值降至 $1/4$ 已把整个区域纳入，再降至 $1/16$，计数仍为 $N_R$。因此即使空间几何和内部密度都没有改变，有限的径向范围也足以让计数斜率从 $-3/2$ 转为 $0$。

## 1.3　换成星等以后，同一限制写成指数权重

取同一波段的通量零点 $f_0>0$、相应星等 $m_0$，定义视星等 $m=m_0-\tfrac52\log_{10}(f/f_0)$。记 $r_0=10\,\mathrm{pc}$，以同一个天体放在距离 $r_0$ 时的视星等定义绝对星等 $M$。通量比只由距离平方决定，所以

$$
m-M=5\log_{10}(r/r_0).
$$

因此视星等限制 $m\le m_{\mathrm{lim}}$ 给 $r_{\max}(M)=r_0\,10^{(m_{\mathrm{lim}}-M)/5}$。当径向范围不设外边界时，

$$
V_{\max}(M)=V_0\,10^{-3M/5},\qquad
V_0=\frac{\Delta\Omega}{3}r_0^3\,10^{3m_{\mathrm{lim}}/5}.
\tag{1.4}
$$

星等数值越小越亮，故 (1.4) 中的体积越大。若保持总体不变而改变 $m_{\mathrm{lim}}$，(1.3) 也可写为 $\overline N(\le m_{\mathrm{lim}})\propto 10^{0.6m_{\mathrm{lim}}}$。这说明星等截断怎样让同一个总体中的不同光度得到不同的可见体积。[第二章](02_malmquist_shift_and_magnitude_distributions.md) 会将这个权重作用到一条具体的绝对星等分布上。

## 习题

<div data-mb-exercise="flux-depth-scaling-and-solid-angle">

**1.1　同时改变阈值和天区。** 在无限均匀模型中，把通量阈值改为原来的 $1/4$，把天区立体角改为原来的 $1/2$。求固定光度的最远距离倍数及整个目录的期望计数倍数。

</div>

<div data-mb-exercise="two-luminosity-class-selection">

**1.2　两个等密度群的入选比例。** 有两个离散光度群，光度 $L_2=4L_1$，且二者的空间数密度相同。对无外径限制的通量限巡天，求目录中两个群的期望计数之比，以及亮群在期望总数中的比例。

</div>

<div data-mb-exercise="finite-count-slope-break">

**1.3　有限标准烛光群的转折。** 在归一单位中取 $L_0/(4\pi)=36$、$R=3$ 的单光度群。求使可见半径恰到 $R$ 的阈值，并求阈值为 $16$ 和 $1$ 时的期望计数占全区域总期望计数的比例。转折前后有哪些对数斜率？

</div>

<div data-mb-exercise="radial-window-effective-volume">

**1.4　去掉中心的距离窗。** 若关系 (1.1) 的巡天另要求 $r_{\min}\le r\le R$，其中 $0<r_{\min}<R<\infty$，求给定光度的可见体积。怎样的光度可能拥有零可见体积？

</div>

<div data-mb-exercise="magnitude-reach-and-spatial-cap">

**1.5　相差五星等的两个天体。** 取两个天体的绝对星等为 $-1$ 和 $4$，巡天的视星等上限为 $m_{\mathrm{lim}}=9$。无空间外界时，求二者的最远距离比与可见体积比。若巡天限制 $R=30r_0$，体积比变为多少？

</div>

[查看习题解答](SOLUTIONS.md#第一章)
