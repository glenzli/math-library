# 第十九章　那些法向稍有测偏，拼回的图形会差多少

只把每条边的外法向四舍五入到最近的网格点，角度误差看似很小，结果却可能连一圈都闭合不了。先得使长度数据仍满足两个平衡条件，才谈得上多边形和原图的距离。上一章给出的圆周核可以写成一段初等函数，它一方面把法向搬动的代价变成可算的 Hausdorff 界，另一方面告诉我们怎样把一个方向的长度分到相邻两个网格点，而不丢掉闭合所需的向量。

## 19.1　显式的圆周核和它的斜率

记 $d_{\mathbb T}$ 为角度的最短弧长距离。在 $0\le t\le2\pi$ 上，第十八章的核（18.3）可写为
$$
G(t)=-\frac{\cos t}{4\pi}+\frac{\pi-t}{2\pi}\sin t.
\tag{19.1}
$$

**证明。** 对右边作周期延拓，端点函数值相同。在开区间 $(0,2\pi)$ 以内，$t\sin t$ 在 $1+\partial_t^2$ 下变成 $2\cos t$，故此处的方程右端是 $-\cos t/\pi$。函数的导数在 $0$ 处由左边的 $-1/2$ 跳到右边的 $1/2$，因而分布方程多出一份 $\delta_0$。对 $\sin t$ 的配对因 $t\mapsto2\pi-t$ 对称而为零。对 $\cos t$，第二项的积分
$$
\frac{1}{4\pi}\int_0^{2\pi}(\pi-t)\sin(2t)\,\mathrm dt=\frac14
$$
由分部积分得到，正好与第一项的积分 $-1/4$ 抵消。所以（19.1）也去掉了一阶谐波；它与（18.3）之差满足齐次方程且无这两个谐波，故为零。$\square$

由显式式子，$|G(t)|\le M$，其中可取 $M=1/2+1/(4\pi)$。其导数在开区间是
$$
G'(t)=-\frac{\sin t}{4\pi}+\frac{\pi-t}{2\pi}\cos t,
$$
所以沿任一弧分段使用导数界得 $|G(t)-G(s)|\le Ld_{\mathbb T}(s,t)$，亦可取 $L=1/2+1/(4\pi)$。这两个常数不要求最优，但不会随输入的图形变瘦或出现角点而变大。

## 19.2　如何把法向的搬运误差变成形状误差

记 $K_\mu$ 为归零代表。对于总质量相同的两份非负圆周测度，定义 $\Gamma(\mu,\nu)$ 为边缘等于 $\mu$ 和 $\nu$ 的非负测度的集合，并写
$$
W_1(\mu,\nu)=\inf_{\gamma\in\Gamma(\mu,\nu)}
\int_{\mathbb T^2} d_{\mathbb T}(\phi,\psi)\,\mathrm d\gamma(\phi,\psi).
$$
这里不必将总质量归一为一；搬动的代价等于长度质量乘角距离。质量为零时只能取零耦合，正质量时去掉共同的总质量因子后可用两测度的乘积构成一个耦合。

**定理 19.1（恢复的稳定性）。** 若 $\mu,\nu$ 均满足平衡且总质量相同，则
$$
d_{\mathrm H}(K_\mu,K_\nu)\le L\,W_1(\mu,\nu).
\tag{19.2}
$$
若 $\mu_j$ 与 $\mu$ 都平衡且 $\mu_j$ 弱收敛到 $\mu$，即对连续函数的积分收敛，则归零图形也在 Hausdorff 距离下收敛，此项不要求总质量相同。反过来，Hausdorff 收敛推出对应测度弱收敛。

**证明。** 任取一份耦合 $\gamma$，用它的两个边缘把支撑函数的差写成
$$
h_{K_\mu}(\theta)-h_{K_\nu}(\theta)
=\int\bigl[G(\theta-\phi)-G(\theta-\psi)\bigr]\,\mathrm d\gamma(\phi,\psi).
$$
用 $L$ 控制核差，结果与 $\theta$ 无关。定理 4.10 把支撑函数的匀差认作 Hausdorff 距离；再取所有耦合上的下确界，即得（19.2）。

对于弱收敛，试验函数 $1$ 说明总质量有共同上界，于是各 $G*\mu_j$ 共享一个 Lipschitz 常数。对固定 $\theta$，连续的 $G(\theta-\cdot)$ 可作试验，所以逐点收敛；再用圆周的有限角度网和共同的 Lipschitz 界，将逐点收敛变成一致收敛。反方向已在命题 13.1 证明。$\square$

若不要求 $s(K)=0$，完全一样的测度也可能来自任意远的两份平移，测度误差就不能控制图形在绝对位置上的偏差。式（19.2）不是角误差与逐条边的对应，而是对所有可能的长度质量搬运作比较。

## 19.3　把一个角度分给两边，而不破坏平衡

在圆上取有序网格，记最大相邻间隔为 $0<\Delta_{\max}<\pi$，以实数展开每个区间的角度，最后一个右端可加 $2\pi$。若 $\theta\in[a,b]$ 是其中一段内的方向，记 $\Delta=b-a$，置
$$
\lambda_a(\theta)=\frac{\sin(b-\theta)}{\sin\Delta},
\qquad
\lambda_b(\theta)=\frac{\sin(\theta-a)}{\sin\Delta}.
\tag{19.3}
$$
将方向 $\theta$ 处的质量改分到 $a,b$，比例分别为 $\lambda_a,\lambda_b$。在重合的端点，整份质量仍归该端点，与选哪侧区间无关。积分这一规则，得到集中在网格点上的测度 $\mu_{\mathrm{grid}}$。

**命题 19.2（保平衡的网格化）。** 若 $\mu$ 平衡，则 $\mu_{\mathrm{grid}}$ 也平衡，并且
$$
d_{\mathrm H}(K_\mu,K_{\mu_{\mathrm{grid}}})
\le \mu(\mathbb T)\left[
L\Delta_{\max}\sec(\Delta_{\max}/2)
+M\bigl(\sec(\Delta_{\max}/2)-1\bigr)\right].
\tag{19.4}
$$
若 $K_\mu$ 有内部，则足够细的网格会生成真正的凸多边形，而不退化为点或线段。

**证明。** 对单位向量用行列式解二元线性方程可核对
$$
\lambda_a(\theta)n_a+\lambda_b(\theta)n_b=n_\theta .
$$
两系数非负，积分后保持（18.1）。不过
$$
1\le\lambda_a+\lambda_b
=\frac{\cos(\theta-(a+b)/2)}{\cos(\Delta/2)}
\le\sec(\Delta/2),
$$
所以通常不保持总长度。比较核积分时先把 $G(\cdot-a)$、$G(\cdot-b)$ 换成 $G(\cdot-\theta)$，得到误差至多 $L\Delta_{\max}(\lambda_a+\lambda_b)$；再把系数和改回一，代价至多 $M(\lambda_a+\lambda_b-1)$。对 $\mu$ 积分后就是（19.4）。网格越细，右边趋零。原图若包含半径 $r>0$、中心为 $z$ 的圆盘，那么匀差小于 $r$ 时，新支撑函数仍大于半径 $r-d_{\mathrm H}(K_\mu,K_{\mu_{\mathrm{grid}}})$、同心圆盘的支撑函数，故新图也有内部；由推论 18.2，它是凸多边形。$\square$

这个过程保住的是边向量的和，不是长度本身。网格越密，附加的总长度至多为原质量乘 $\sec(\Delta_{\max}/2)-1$；先保证闭合，再估计边长变化，比不检查全局条件就把各个方向舍入更直接。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**19.1** 从（19.1）直接算 $G(0)$、$G(\pi)$、$G(\pi/2)$ 和 $\int_0^{2\pi}G(t)\,\mathrm dt$；用积分中读出的常数恢复 $\mathrm d\mu=R\,\mathrm d\theta$ 的支撑函数。

</div>

<div data-mb-exercise="ch19-ex02">

**19.2** 取 $\mu=a(\delta_0+\delta_\pi)$、$\nu=a(\delta_\alpha+\delta_{\alpha+\pi})$，其中 $a>0,\ |\alpha|\le\pi/2$。求 $W_1(\mu,\nu)$ 的精确值，以及两个归零恢复集的 Hausdorff 距离。提示：它们是等长且共中心的两条线段。

</div>

<div data-mb-exercise="ch19-ex03">

**19.3** 令 $\mathrm d\mu_k=R(1+\varepsilon\cos(k\theta))\,\mathrm d\theta$，其中 $R>0,\ 0<|\varepsilon|<1,\ k\ge2$。证明 $\mu_k$ 弱收敛到 $\mu=R\,\mathrm d\theta$，但密度差的 $L^1$ 范数不趋零；再算 $d_{\mathrm H}(K_{\mu_k},K_\mu)$。

</div>

<div data-mb-exercise="ch19-ex04">

**19.4** 在间隔为 $\pi/2$ 的四点网格上，对 $\mu=a(\delta_{\pi/4}+\delta_{5\pi/4})$ 作（19.3）的分配。求四个方向的质量、新增总质量与恢复图形的形状。此例为何能让退化图形的网格化变成有内部的图形？

</div>

<div data-mb-exercise="ch19-ex05">

**19.5** 对 $\mathrm d\mu=R\,\mathrm d\theta$ 使用 $N\ge3$ 个等间隔网格点。由积分求每点质量，判断恢复多边形的内切圆半径，再给出它与原圆盘的精确 Hausdorff 距离和随 $N$ 增大的误差阶。

</div>
