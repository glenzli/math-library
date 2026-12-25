# 第三十六章　单点极端看似独立，两个点同时越界还有第二个尺度

只用最大值所在的尺度看两处读数时，如果它们很少一起极端，极限可能把全部质量压到两条坐标轴上。这个极限说明同尺度下的尾相关趋零，却没有告诉我们共同越界到底罕见到什么程度。一个由独立冲击与共同冲击叠成的模型，可以把主尾尺度和远离坐标轴的更稀薄联合尾尺度分开算清。

## 36.1 两个尺度在独立 Pareto 模型里已经不同

设 $A,B$ 独立、都满足 $\mathbb P(A>t)=\mathbb P(B>t)=t^{-\alpha}$，$t\ge1$，$\alpha>0$。记 $\nu_\alpha$ 为 $(0,\infty]$ 上尾测度 $\nu_\alpha((x,\infty])=x^{-\alpha}$，它在 $(0,\infty)$ 上有密度 $\alpha x^{-\alpha-1}$，在 $\infty$ 处无原子。则对 $x,y>0$，充分大 $t$ 时
$$
 \mathbb P(A>tx)=t^{-\alpha}x^{-\alpha},\qquad
 \mathbb P(A>tx,B>ty)=t^{-2\alpha}x^{-\alpha}y^{-\alpha}.
 \tag{36.1}
$$
放大 $t^\alpha$ 后，第二个概率趋零；放大 $t^{2\alpha}$ 后，它却给出乘积尾测度。前一种极限在坐标轴上，后一种只看同时远离两轴的区域，因为乘同一 $t^{2\alpha}$ 后，一边大一边小的主质量会变得无界。这个限定到内部区域后出现的补充尺度，称为隐正则变化中的内部尺度；它不是替代主尺度，而是补上主尺度丢掉的同时越界。

## 36.2 加一个比单点尾薄的共同冲击

令另一个独立的 $Z$ 满足 $\mathbb P(Z>t)=t^{-\beta}$，$t\ge1$，其中 $\beta>\alpha$。观测为
$$
 X=\max(A,Z),\qquad Y=\max(B,Z).
 \tag{36.2}
$$
$\beta$ 大于 $\alpha$，故共同冲击在每个单点中是次要的。它能否在“双点一起大”的事件中发挥主要作用，则要与两股独立冲击同时发生的指数 $2\alpha$ 比较。

**命题 36.1（联合尾的精确分解）。** 写 $m=\min(x,y)$、$M=\max(x,y)$。对 $t m\ge1$，
$$
 \begin{aligned}
 \mathbb P(X>tx,Y>ty)
 &=t^{-\beta}M^{-\beta}\\
 &\quad +t^{-\alpha-\beta}(m^{-\beta}-M^{-\beta})M^{-\alpha}\\
 &\quad +(1-t^{-\beta}m^{-\beta})t^{-2\alpha}x^{-\alpha}y^{-\alpha}.
 \end{aligned}
 \tag{36.3}
$$
各边缘尾均满足 $\mathbb P(X>t)\sim t^{-\alpha}$、$\mathbb P(Y>t)\sim t^{-\alpha}$。

**证明。** 若 $x\le y$，将共同冲击分在 $Z>ty$、$tx<Z\le ty$、$Z\le tx$ 三种互斥情形。第一种直接让两点超标；第二种只让 $X>tx$，还要独立的 $B>ty$；第三种两点都须自己的独立冲击越界。代入各尾概率即得（36.3），反序时交换两点。边缘不越界的概率为 $(1-t^{-\alpha})(1-t^{-\beta})$，相减取补得到渐近式。

**定理 36.2（主尺度不变，内部尺度分三种）。** 令 $\gamma=\min(\beta,2\alpha)$。主尺度 $t^\alpha$ 在任意正的两个阈值上给
$$
 \lim_{t\to\infty}t^\alpha\mathbb P(X>tx)=x^{-\alpha},
 \quad
 \lim_{t\to\infty}t^\alpha\mathbb P(Y>ty)=y^{-\alpha},
 \quad
 \lim_{t\to\infty}t^\alpha\mathbb P(X>tx,Y>ty)=0.
$$
而内部尺度满足
$$
 \lim_{t\to\infty}t^\gamma\mathbb P(X>tx,Y>ty)=
 \begin{cases}
  \max(x,y)^{-\beta},&\beta<2\alpha,\\
  x^{-\alpha}y^{-\alpha}+\max(x,y)^{-2\alpha},&\beta=2\alpha,\\
  x^{-\alpha}y^{-\alpha},&\beta>2\alpha .
 \end{cases}
 \tag{36.4}
$$

**证明。** 命题 36.1 已给边缘。内部极限由（36.3）逐项计算：首项指数 $\beta$，独立冲击项主阶指数 $2\alpha$；中间项指数 $\alpha+\beta$ 严格更大，第三项乘括号中的修正也为高阶。乘 $t^\gamma$ 后只有指数等于 $\gamma$ 的项保留，而 $\gamma>\alpha$，故在主尺度上联合尾为零。

## 36.3 如何把尾矩形解释为整块空间上的测度

主尺度的三个极限刻画测度
$$
 \mu_{\rm ax}(dx,dy)=\nu_\alpha(dx)\delta_0(dy)
                         +\delta_0(dx)\nu_\alpha(dy),
$$
在去掉原点的第一象限，质量在两条轴上。内部尺度的极限测度在 $(0,\infty]^2$ 上，依三种情况分别是 $\nu_\beta$ 经 $z\mapsto(z,z)$ 推送的对角测度、对角与乘积测度之和，以及 $\nu_\alpha\otimes\nu_\alpha$。例如对角推送落在 $(x,\infty]\times(y,\infty]$ 的质量是 $\nu_\beta((\max(x,y),\infty])$，恰对应（36.4）的公共项。

**命题 36.3（由阈值计数得到连续测试量）。** 对内部尺度，若 $g$ 是有界连续函数、支撑离任一坐标轴有正距离，则
$$
 t^\gamma\,\mathbb E[g(X/t,Y/t)]\longrightarrow \int g\,d\mu_{\rm in},
 \tag{36.5}
$$
其中 $\mu_{\rm in}$ 是上一段给出的对应测度。对主尺度，若 $g$ 是有界连续函数、支撑离原点有正距离（可与轴相交），同式以 $\alpha$、$\mu_{\rm ax}$ 代替 $\gamma$、$\mu_{\rm in}$。这里在每条坐标轴的 $[0,\infty]$ 上使用紧化坐标 $x/(1+x)$ 理解连续性。

**证明。** 在内部情形，选 $\delta>0$，使支撑落在 $[\delta,\infty]^2$ 上，并可取 $\delta$ 略小以在边界留下一个零带。这个区域的放大总质量一致有界，因它被包含在正阈值 $\delta/2$ 的联合尾内。用正阈值分割紧化区域，每个矩形的质量由有限差分的尾矩形质量给出，因此由（36.4）收敛；极限测度在正阈值的垂直线或水平线上都没有原子质量，包含哪一侧边界不改变极限。用紧区域上一致连续性把 $g$ 夹到网格上下阶梯函数之间，总误差由最大网格振荡乘一致总质量控制，细化网格即得内部结论。

主尺度时，支撑落在 $\{x\ge\delta\}\cup\{y\ge\delta\}$ 上，总质量用两个边缘尾界控制。以正阈值切分每条轴，最靠近零的一个区间保留 0。只要矩形不同时含两个近零区间，它的质量仍可由边缘和联合尾相减求出；同时含两个近零区间的矩形可令 $g=0$。按定理 36.2，两个坐标均离零的矩形极限质量为零，轴边矩形由边缘尾给质量，正是 $\mu_{\rm ax}$。同样的网格论证完成结论。

## 36.4 尾相关为零，并不等于远尾事件可当独立

由（36.4）和边缘尾，在同一阈值上
$$
 \mathbb P(Y>t\mid X>t)\sim C_\gamma t^{-(\gamma-\alpha)},\qquad
 C_\gamma=
 \begin{cases}
 2,&\beta=2\alpha,\\
 1,&\beta\ne2\alpha .
 \end{cases}
$$
无论 $\beta>\alpha$ 处在哪一侧，这个条件概率都趋零。但当 $\alpha<\beta<2\alpha$ 时，它衰减得比由独立模型给出的 $t^{-\alpha}$ 慢。若采用独立假设估算两处设备同时过载的频率，就会漏掉主导的共同冲击。反过来，若 $\beta>2\alpha$，即使存在共同冲击，内部尺度的首项仍来自独立成分。下一章将用已经发生共同越界的样本，进一步区分对角来源和分散来源。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 若两点都是独立 Pareto、$\alpha=2$，求 $\mathbb P(A>2t,B>3t)$，并说明以 $t^2$ 和 $t^4$ 放大分别得到什么极限。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 在共同冲击模型中取 $\alpha=1,\beta=3/2$，两个阈值为 $2t,3t$。求内部尾指数与该联合概率的首项。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 比较 $\alpha<\beta<2\alpha$ 和 $\beta>2\alpha$ 时 $\mathbb P(Y>t\mid X>t)$ 的幂次。两情形是否都能说渐近尾相关为零？

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 取 $\alpha=1,\beta=2$，计算 $t^2\mathbb P(X>t,Y>2t)$ 的极限，并分别标出对角与乘积两部分的贡献。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 改取 $\beta=\alpha$（不满足定理 36.2 的前提）。从模型直接求边缘尾和相同阈值的联合尾首项。此时 $\lim_{t\to\infty}\mathbb P(Y>t\mid X>t)$ 是多少？

</div>
