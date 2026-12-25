# 第四十章　Kerr 黑洞接近极端自旋时，影缘为什么会长出一条直边

上一章在小自旋下看到的主要变化是整张影缘偏移，真正的形变要到更高一阶。在相反的极端附近，若在轨道半径固定的公式中直接令自旋达到极端，得到的曲线看似少了一段。缺掉的不是某个解的符号，而是一整族半径同时向视界收缩的光线。它们在径向坐标上挤到一点，在远处的屏幕上却仍占一条竖线。我们用两个不同尺度分开这些轨道，并说明什么时候可以把所得的两片结果拼成完整的极限影缘。

## 40.1　让自旋和球形半径同时保持可见

沿用前两章的 $G=c=1$，设质量 $M>0$，以
$$
 \epsilon=\sqrt{1-(a/M)^2},\quad a_*=\sqrt{1-\epsilon^2},\quad
 u=\frac{r_0-M}{M}
$$
表示次极端程度、无量纲自旋和球形临界轨道的半径。外视界在 $u=\epsilon$，只有 $u>\epsilon$ 的轨道使用 (38.3)–(38.4)。依次记 $X=\xi/M,\ B_*=B/M^2,\ H=\eta/M^2$。直接代入 (38.4) 有
$$
 X=\frac{2-u^2+\epsilon^2+2\epsilon^2/u}{a_*},\quad
 B_*=4(1+u)^2\left(1-\frac{\epsilon^2}{u^2}\right),\quad
 H=B_*-(X-a_*)^2 .
 \tag{40.1}
$$
推导时，$\Delta(r_0)/M^2=u^2-\epsilon^2$，而 $a\xi=r_0^2+a^2-2r_0\Delta(r_0)/(r_0-M)$，其中最容易漏掉的正项来自最后一个分母。赤道观察 $\iota=\pi/2$，以质量为屏幕长度单位写 $x=\alpha/M,\ y=\beta/M$，则 $x=-X,\ y=\pm\sqrt H$，并只保留 $H\ge0$ 的轨道。

## 40.2　固定半径与贴近视界，得到两个不同答案

固定 $u>0$ 令 $\epsilon\to0$，(40.1) 给
$$
 x_{\mathrm{out}}=-2+u^2,\qquad
 y_{\mathrm{out}}^2=3+8u+6u^2-u^4.
 \tag{40.2}
$$
由于 $3+8u+6u^2-u^4=(1+u)^3(3-u)$，赤道外弧落在 $0<u\le3$。它在 $u\downarrow0$ 时只趋向 $(-2,\pm\sqrt3)$ 两点。

现在令 $u=\epsilon R$，其中 $R>1$ 固定，保留半径相对于视界分离的比例。此时
$$
 X=2+\frac{2\epsilon}{R}+O_R(\epsilon^2),\qquad
 H=3-\frac{4}{R^2}+O_R(\epsilon).
 \tag{40.3}
$$
这族轨道趋向同一横坐标 $x=-2$，纵坐标却随 $R$ 变化。只要 $R>2/\sqrt3$，在足够小的 $\epsilon$ 下就可见，得到 $0<|y|<\sqrt3$ 的两半线段。连同两端和 $y=0$，形成光学几何中常称的近视界线段；参见 [Gralla、Lupsasca 与 Strominger，附录 A](https://arxiv.org/abs/1710.11112)。这里只谈临界曲线及其极限，不许从线段本身推断天体发光亮度。

**定理 40.1（赤道影缘的集合极限）。** 当 $\epsilon\downarrow0$，次极端赤道影缘在无量纲屏幕上趋于
$$
 \{(-2,y): |y|\le\sqrt3\}
 \ \cup\
 \{(-2+u^2,\ \pm\sqrt{3+8u+6u^2-u^4}):0\le u\le3\}.
 \tag{40.4}
$$
这里是紧集的 Hausdorff 收敛：每条曲线上的点离候选集合都趋于零，候选上的点也可以由小 $\epsilon$ 曲线逼近。

**证明。** 由 (38.3) 约化，赤道可见条件的符号等于
$$
 H\ge0\quad\Longleftrightarrow\quad
 3u^2-u^3-4\epsilon^2\ge0 .
 \tag{40.5}
$$
可见 $u$ 始终不超过 $3$，(40.1) 的屏幕坐标也一致有界，因为 $\epsilon^2/u\le\epsilon$。取任意一串可见点，沿子列令 $u$ 收敛：若极限为正，落在 (40.2) 的外弧；若趋零，再令 $\epsilon/u\to k\in[0,1]$，得到 $X\to2,\ H\to3-4k^2\ge0$，故点落在线段上。这说明不会漏列其他极限点。

反过来，外弧的 $0<u<3$ 有严格正的 $H$ 极限，可固定 $u$ 逼近；$u=3$ 的端点可取 $u=3-\sqrt\epsilon$，由 (40.5) 可见。线段内部去掉 $y=0$ 由 (40.3) 给出；$y=0$ 可取 (40.5) 在 $u=\epsilon$ 外的较小根，因为左端在 $u=\epsilon$ 为负，而在 $u=2\epsilon$ 时对足够小的 $\epsilon$ 为正，该根趋零。两个接缝点可取 $u=\sqrt\epsilon$，使 $u\downarrow0$ 且 $\epsilon/u\to0$。这些逼近对所有足够小的 $\epsilon$ 可选。对紧候选集用有限小网覆盖，即可从逐点逼近升级为所述双向集合收敛。$\square$

## 40.3　两片曲线不是在接缝处折弯

在上端接缝，(40.2) 给 $y_{\mathrm{out}}-\sqrt3=4u/\sqrt3+O(u^2)$，而 $x_{\mathrm{out}}+2=u^2$。消去参数得到
$$
 x_{\mathrm{out}}+2
   =\frac3{16}(y_{\mathrm{out}}-\sqrt3)^2
      +O\bigl((y_{\mathrm{out}}-\sqrt3)^3\bigr).
 \tag{40.6}
$$
线段写成 $x=-2$，因此切向在接缝都是竖直，局部把 $x$ 写成 $y$ 的函数是 $C^1$，却不是 $C^2$：外弧的二阶导数趋于 $3/8$，线段侧为零。图上出现一条直边，不意味着交界处有一个尖角。

另一个不能交换的极限在径向不稳定性上。令 $\widetilde{\mathcal R}(\bar r)=\mathcal R(M\bar r)/M^4$，$\bar r=r/M$，则 (38.5) 给
$$
 \widetilde{\mathcal R}''(1+u)=8(1+u)\left(u+\frac{\epsilon^2}{u^2}\right).
 \tag{40.7}
$$
对 $u=\epsilon R$ 的固定近视界比例，二阶导数趋向 $8/R^2$；对 $u\to0,\ \epsilon/u\to0$ 的接缝路径则趋零。任何 $\epsilon>0$ 的外部球形轨道仍径向不稳定。这里量的是径向势在指定尺度下的二阶导，不能把这些数直接当成远处观察者时间下的衰减率。下一章将改变观察倾角，并找出直线消失时夹在两个极限之间的新尺度。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1　先化无量纲再取极限。** 从 (38.4) 重推 (40.1) 的 $X,B_*$，分别指出 $\epsilon^2/u$ 和 $\epsilon^2/u^2$ 在哪里出现。为什么固定 $u$ 的展开不能用于所有 $u>\epsilon$？

</div>

<div data-mb-exercise="ch40-ex02">

**40.2　赤道的最内可见半径。** 从 (40.5) 求较小零根 $u_{\min}$，展开到 $\epsilon^2$。物理视界在 $u=\epsilon$，检查半径差的主项符号。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3　构造线段上的三个位置。** 给出分别趋向 $y=0$、$|y|=1$、$|y|=\sqrt3$ 的可见轨道序列，并说明为什么接缝点不能由某个固定且有限的 $R$ 给出。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4　先靠视界再把视界变成极端，会看见同一件事吗。** 对固定 $R>2/\sqrt3$ 的 $u=\epsilon R$，求极限 $H$ 和 $\widetilde{\mathcal R}''$。再与 $u=\sqrt\epsilon$ 比较，找出两个不同量各自保留的尺度。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5　有直边，不一定有尖角。** 独立展开 (40.2) 上弧，给出接缝处 $x$ 关于 $y$ 的左右一阶和二阶导数，说明拼接是 $C^1$ 但非 $C^2$。

</div>

[查看习题解答](SOLUTIONS.md#第四十章)
