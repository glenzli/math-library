# 第七十章　从内容密度恢复 Young 图边界：Plancherel 形状的一致极限

前一章证明，按 Plancherel 分布随机生成的大小为 $n$ 的杨图，其全部格的内容除以 $\sqrt n$ 后，经验测度在概率中趋于一个明确的概率密度。这个密度不只是一个关于编号的统计结果；在将杨图转到以内容为横坐标的坐标系后，沿某一条内容直线的截面长度恰由边界高度减去绝对值函数决定。因此只需把离散格内容与连续面积的投影对应起来，就可从密度极限恢复整个边界的极限函数。杨图边界还有统一的 Lipschitz 性，这将测度的弱收敛加强为边界在全实轴上的一致收敛，得到经典的 Vershik–Kerov–Logan–Shepp 曲线。

## 70.1 以内容为横坐标的折线

将杨图画在第一象限，横坐标为 $x$，纵坐标为 $y$。第 $i$ 行、第 $j$ 列的单位格用矩形
$$
 [j-1,j]\times[i-1,i]
$$
表示。它们合成向左下方封闭的区域（内部点向任一坐标轴减小坐标仍留在杨图中），面积为 $n=|\lambda|$。忽略边缘的测度零集合。使用坐标变换
$$
 u=x-y,\qquad v=x+y.
$$
反变换为 $x=(v+u)/2,\ y=(v-u)/2$。面积元素满足
$$
 dx\,dy=\frac12\,du\,dv.
$$
第一象限在新坐标中满足 $v\ge|u|$。由于杨图沿两个坐标同时减小仍保留，在给定 $u$ 的直线上，与图的交集若非空就从 $v=|u|$ 开始，直到一个最高点。定义上边界函数 $\omega_\lambda(u)$ 为该最高高度；若无正长度截面，则令 $\omega_\lambda(u)=|u|$。因此杨图区对应
$$
 |u|\le v\le\omega_\lambda(u).
$$
在原坐标中，外侧楼梯边界从 $(0,\ell(\lambda))$ 走到 $(\lambda_1,0)$，每段水平向右或竖直向下。对这些段，$u$ 单调增加，而 $v$ 对 $u$ 的斜率分别为一或负一；两端延伸为绝对值函数。因此 $\omega_\lambda$ 是连续的 $1$-Lipschitz 函数，且
$$
 \omega_\lambda(u)\ge|u|,\qquad
 \frac12\int_{\mathbb R}(\omega_\lambda(u)-|u|)\,du=n.
$$

## 70.2 内容经验测度与连续截面密度

对非空杨图，把横、纵坐标同时除以 $\sqrt n$，将俄罗斯坐标（即 $u,v$ 坐标）中的归一化边界记为
$$
 \overline\omega_\lambda(u)=n^{-1/2}\omega_\lambda(\sqrt n\,u).
$$
归一化杨图面积为一。它的均匀面积测度沿内容横坐标投影的密度为
$$
 g_\lambda(u)=\frac12(\overline\omega_\lambda(u)-|u|).
$$
该密度非负且积分为一，且所有 $g_\lambda$ 都是 $1$-Lipschitz，因为归一化折线及绝对值函数各为 $1$-Lipschitz。

前一章使用的是离散格内容经验测度
$$
 \eta_\lambda=\frac1n\sum_{(i,j)\in\lambda}
                     \delta_{(j-i)/\sqrt n}.
$$
两者在归一化尺度上非常接近。事实上，先均匀选一个格，再在该格内均匀选连续点，就给原图的均匀面积测度；每格面积相同。对格 $(i,j)$ 内点 $(x,y)$，
$$
 |(x-y)-(j-i)|\le1.
$$
所以连续投影的归一化位置与离散内容的位置有一个显式耦合，其距离至多 $1/\sqrt n$。任一有界 Lipschitz 测试函数 $f$ 因而满足
$$
 \left|\int f(u)g_\lambda(u)\,du-\int f\,d\eta_\lambda\right|
 \le\frac{\operatorname{Lip}(f)}{\sqrt n}.
$$
这个估计也可对任意有界连续函数使用紧集截断：此前已知 $\eta_{\lambda^{(n)}}$ 弱收敛于紧支撑的确定测度，故在某个足够大的区间外质量小，而且上述耦合使连续位置至多偏离 $1/\sqrt n$；在稍大的闭区间上 $f$ 一致连续。因此连续投影密度的测度也在概率意义下弱收敛于同一个极限。

由[上一章的全格内容分布极限](69_semicircle_transition_measure_and_empirical_content_mixture.md)，此极限概率密度在 $|u|<2$ 为
$$
 g(u)=\frac1{\pi}
 \left(\sqrt{4-u^2}
       -|u|\arctan\frac{\sqrt{4-u^2}}{|u|}\right),
$$
其中在零点连续延拓为 $2/\pi$，在区间外为零。它连续，且在正半区 $0<u<2$ 导数为 $-\arccos(u/2)/\pi$；由对称性，其负半区导数绝对值同样不超过 $1/2$。因此 $g$ 是紧支撑的 $1/2$-Lipschitz 密度。

## 70.3 从弱收敛到一致边界收敛

要得到边界曲线的一致收敛，需比积分弱收敛更强的结论。一般概率密度序列即使弱收敛，也未必一致收敛；此处可以利用所有杨图投影密度具有同一个 Lipschitz 常数。

**引理。** 设 $g_n$ 是随机非负概率密度，全部具有共同 Lipschitz 常数 $L$，并以概率意义弱收敛为确定的紧支撑连续 Lipschitz 密度 $g$。则
$$
 \sup_{u\in\mathbb R}|g_n(u)-g(u)|\xrightarrow{\mathrm P}0.
$$

**证明。** 先固定任一点 $x$ 和 $h>0$。Lipschitz 条件给
$$
 \left|g_n(x)-\frac1{2h}\int_{x-h}^{x+h}g_n(u)\,du\right|
 \le Lh/2,
$$
对 $g$ 有同样估计，常数取其 Lipschitz 常数。由于极限密度连续、区间端点质量为零，弱收敛在概率意义下给该固定区间的积分收敛（可用两侧连续函数近似区间指示函数）。先取 $h$ 足够小，再令 $n$ 增大，得到 $g_n(x)\to g(x)$ 在概率中成立。固定一个有界区间，在其中取足够细的有限网格，网格点同时收敛的概率趋于一，再利用两函数的共同连续性模量，即得在该区间上一致收敛于概率意义。

最后控制远端。取 $R$ 严格大于 $g$ 支撑的半径，$g_n$ 在 $[-R,R]$ 外的总质量在概率中趋于零。若有 $|x|>R+1$ 且 $g_n(x)\ge\varepsilon>0$，则在 $[x-h,x+h]$ 中有 $g_n\ge\varepsilon/2$，其中可取 $h=\min(1/2,\varepsilon/(2\max(L,1)))$。该区间完全在 $[-R,R]$ 外，并给至少 $h\varepsilon$ 的质量，与远端质量在概率中趋零不相容。由于 $g$ 在这里为零，远端的最大误差也在概率中趋于零。与有界区间上的结论合并即得所需。证毕。

应用引理于 $g_{\lambda^{(n)}}$，并注意 $\overline\omega_\lambda=|u|+2g_\lambda$，便得到一致极限
$$
 \sup_{u\in\mathbb R}
  |\overline\omega_{\lambda^{(n)}}(u)-\Omega(u)|
 \xrightarrow{\mathrm P}0,\qquad
 \Omega(u)=|u|+2g(u).
$$
当 $|u|\le2$ 时，使用 $\arccos(|u|/2)=\arctan(\sqrt{4-u^2}/|u|)$ 并作连续延拓，得到经典曲线
$$
 \boxed{\displaystyle
 \Omega(u)=
 \begin{cases}
 \dfrac2\pi\left(u\arcsin(u/2)+\sqrt{4-u^2}\right),
      &|u|\le2,\\
 |u|,&|u|\ge2.
 \end{cases}}
$$
其归一化区域面积为一，边界斜率绝对值不超过一。这一证明从内容矩和截面几何推导了 Plancherel 杨图的俄罗斯坐标极限形状，并未借用最长递增子序列的边缘极限定理。下一章将把该曲线还原到普通行列坐标，说明从一致形状极限能推出哪些行长结论，以及哪些更精确的边缘结论仍需单独研究。

## 习题

<div data-mb-exercise="ch70-ex01">

证明坐标变换 $u=x-y,v=x+y$ 的面积 Jacobian 为 $1/2$，并用此推导面积公式
$n=\frac12\int(\omega_\lambda(u)-|u|)\,du$。

</div>

<div data-mb-exercise="ch70-ex02">

对单行杨图 $\lambda=(m)$（$m\ge1$），直接写出未归一化俄罗斯边界 $\omega_\lambda(u)$ 的各线性段及断点，并核对面积为 $m$。

</div>

<div data-mb-exercise="ch70-ex03">

证明离散格内容与连续面积投影之间存在距离至多 $1/\sqrt n$ 的耦合，并求二者对一个 Lipschitz 常数为三的函数的积分差上界。

</div>

<div data-mb-exercise="ch70-ex04">

直接对极限曲线 $\Omega$ 在 $(-2,2)$ 上求导，证明它是 $1$-Lipschitz 的，并计算 $\Omega(0),\Omega(2),\Omega'(0)$。

</div>

<div data-mb-exercise="ch70-ex05">

说明弱收敛为何不能直接推出密度一致收敛，并写出一个峰值始终不消失但积分质量趋零的反例（允许加入到一固定连续概率密度后再归一化）。指出本章使用哪一个额外条件避免这种反例。

</div>
