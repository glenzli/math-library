# 第十八章　慢扫鞍结的尺度与 Airy 延迟

缓慢增加参数时，静态平衡支在折叠点消失，轨迹却不会就在同一刻离开。要算这段延迟，既不能在消失后继续套静态根，也不能把原来的小参数直接丢掉。本章把时间、状态与扫参速率一起缩放，求出一个有明确常数的模型。随后要分清：数学方程的极点和实验上先达到一个有限阈值的时刻，并不是同一个读数。

## 18.1 静态根的消失不提供退出时刻

考虑精确的一维方程
$$
\epsilon\frac{dx}{dt}=t+x^2,\qquad \epsilon>0.
\tag{18.1}
$$
这里 $t$ 是慢扫参量，也可理解为慢时间；真正以快时钟 $\tau$ 记时就是 $t=\epsilon\tau$，此时 $dx/d\tau=\epsilon\tau+x^2$。冻结参数 $t<0$ 后，静态根是 $\pm\sqrt{-t}$。对固定参数的右端求 $x$ 导数，负根一侧为负，正根一侧为正，所以前者局部吸引、后者局部排斥。$t=0$ 时二者合并，$t>0$ 时没有静态根。该结论只涉及逐时冻结的方程，不能决定（18.1）的运动何时离开。

**命题 18.1（保留三项的尺度）。** 要使扫参项、二次项、时间导数在同一尺度上平衡，可写
$$
t=\epsilon^{2/3}s,\qquad x(t)=\epsilon^{1/3}y(s),
$$
此时方程化为
$$
\frac{dy}{ds}=s+y^2 .
\tag{18.2}
$$

**证明。** 若先写 $t=\epsilon^a s$、$x=\epsilon^b y$，三项的指数分别为 $a,2b,1+b-a$。令它们相等，唯一解为 $a=2/3,b=1/3$。直接代入约去公共因子 $\epsilon^{2/3}$，得到（18.2）。这不是丢弃较低阶项后的近似；三项都保留时，（18.1）与（18.2）完全等价。

在快时间下，$t$ 的 $O(\epsilon^{2/3})$ 延迟对应 $\tau$ 的 $O(\epsilon^{-1/3})$ 延迟，所以“扫得越慢，离静态折叠参数越近”和“以快钟计时等得越久”并不矛盾。

## 18.2 Riccati 方程如何变成线性方程

**命题 18.2（对数导数变换）。** 每条（18.2）的解在其存在区间上可写成 $y=-u'/u$，其中 $u$ 无零点且满足
$$
u''+su=0 .
\tag{18.3}
$$
反之，任何该线性方程的非零解在其无零点区间上给出 Riccati 解。将 $u$ 乘非零常数不改变 $y$。

**证明。** 对 $y=-u'/u$ 微分得 $y'=y^2-u''/u$，代入（18.2）即得（18.3）。反向给定 $y$，在区间内选 $s_0$，取 $u(s)=\exp(-\int_{s_0}^{s}y(v)\,dv)$，则 $u\ne0$ 且 $y=-u'/u$，同一求导计算证得线性方程。任意初始值也可通过 $u(s_0)=1,u'(s_0)=-y(s_0)$ 编码。

令 $z=-s$，将（18.3）写成 Airy 方程 $w''(z)=zw(z)$。这里用标准两解 $\operatorname{Ai},\operatorname{Bi}$，并明确使用它们的几条已知性质。对 $z\to+\infty$，
$$
\begin{aligned}
\operatorname{Ai}(z)&\sim \frac{e^{-(2/3)z^{3/2}}}{2\sqrt\pi\,z^{1/4}},
&\frac{\operatorname{Ai}'(z)}{\operatorname{Ai}(z)}
   &=-\sqrt z-\frac{1}{4z}+O(z^{-5/2}),\\
\operatorname{Bi}(z)&\sim \frac{e^{(2/3)z^{3/2}}}{\sqrt\pi\,z^{1/4}},
&\frac{\operatorname{Bi}'(z)}{\operatorname{Bi}(z)}&\sim \sqrt z.
\end{aligned}
\tag{18.4}
$$
两函数在 $z\ge0$ 上为正。令 $-\alpha$ 为 $\operatorname{Ai}$ 最大的负实零点，$\alpha\approx2.338107$。这些标准数据参见 NIST 的 [Airy 渐近展开](https://dlmf.nist.gov/9.7) 与 [实零点](https://dlmf.nist.gov/9.9)；下面从线性变换推导轨迹，不以数值拟合作为选根判据。

**定理 18.3（从吸引支进入的解与极点）。** 满足
$$
\lim_{s\to-\infty}\frac{y(s)}{\sqrt{-s}}=-1
$$
的解唯一，为
$$
y_*(s)=\frac{\operatorname{Ai}'(-s)}{\operatorname{Ai}(-s)},\qquad s<\alpha .
\tag{18.5}
$$
当 $s\uparrow\alpha$，$y_*(s)\sim(\alpha-s)^{-1}$。在原方程中，第一极点在 $t_*=\alpha\epsilon^{2/3}>0$。

**证明。** 线性通解为 $u(s)=c_1\operatorname{Ai}(-s)+c_2\operatorname{Bi}(-s)$。若 $c_2\ne0$，按（18.4），在 $s\to-\infty$ 时 $u$ 及它对 $s$ 的导数均由该增长项主导；于是 $-u'/u\sim+\sqrt{-s}$，不满足进入条件。若 $c_2=0$，相除得到（18.5）并满足条件。线性方程的非零解不能在一点同时使函数和导数为零，否则由初值唯一性它恒为零；因此 $u(s)=\operatorname{Ai}(-s)$ 在第一实零点 $\alpha$ 为简单零点。它在此前没有零点，向该点从左趋近，有 $u'/u\sim1/(s-\alpha)$，所以 $y_*\sim1/(\alpha-s)$。恢复 $t$ 尺度即得第一极点时刻。

这一路径在静态根消失后仍存在一个正的时间间隔。纯正规式（18.1）的极点不应读成具体器件的无穷振幅；变量通常会在离开局部尺度后受到模型未写入的项影响。下一章只留在（18.1）里，分别比较有限初值、极点和首次越过固定阈值。有关慢扫鞍结的模型背景可参见 [Li、Ye、Qian 与 Huang 的研究](https://arxiv.org/abs/1611.09542)。

## 习题

<div data-mb-exercise="ch18-ex01">

若原式改成 $\epsilon x'=a t+b x^2$，其中 $a,b>0$，用 $t=\ell s,x=m y$ 恢复（18.2），求 $\ell,m$ 和从吸引支进入的极点时刻。

</div>

<div data-mb-exercise="ch18-ex02">

给定（18.2）的初值 $y(s_0)=h$。写出相应线性问题初值。若线性解 $u$ 在 $s_0$ 右边首次在 $s_1$ 为零，证明 Riccati 解在 $s_1$ 左侧不能有限延拓，并确定其趋向无穷的符号。

</div>

<div data-mb-exercise="ch18-ex03">

由（18.4）求固定 $t<0$ 时的慢轨迹 $x_*(t)$ 与冻结吸引根 $-\sqrt{-t}$ 的首个差项。该差项在哪种时间距离下不再相对于根的大小很小？

</div>

<div data-mb-exercise="ch18-ex04">

取 $\epsilon=10^{-3}$。求慢参数的延迟量与对应的快钟延迟量，说明哪个随 $\epsilon$ 减小而增大。

</div>

<div data-mb-exercise="ch18-ex05">

将冻结吸引支的曲线 $-\sqrt{-s}$ 直接代入（18.2），算出它的残差。再试 $-\sqrt{-s}-c/(-s)$，选择 $c$ 使残差的首项消失，并与 Airy 结果比较。

</div>
