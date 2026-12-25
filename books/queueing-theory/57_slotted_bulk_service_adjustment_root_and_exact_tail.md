# 第五十七章　偶尔积出一条很长的队，尾部由哪一个根决定

上一章的单位圆内根决定了队伍靠近空队时的概率。这一章把目光转到另一边：服务能力还有余量，但好几个时隙连续到得太多，能不能让稳态队长的深尾迅速变小？生成函数把两个问题区分得很清楚。靠近空队的信息写在分子里；主导长队频率的是分母在单位圆外的第一个实根。我们不以拟合几条尾概率代替证明，而是先找出真正的奇点，再从其留数计算概率前面的常数。

## 1. 单位圆外的正实根

保留 $c$、$\lambda$、$\Pi(z)$、$B(z)$ 和 $A(z)$ 的记号，且 $0<\lambda<c$。令 $D(z)=z^c-A(z)$，$N(z)=A(z)B(z)$。对 $r>0$，$D(r)=0$ 等价于

$$
c\log r-\lambda(r-1)=0.
$$

左边在 1 处为零且导数为正，在正半轴严格凹并最终趋到负无穷。因此有且只有一个根 $r_\star>1$，在 $(1,r_\star)$ 上左边严格正。由此知道分母在 $1<|z|<r_\star$ 内不会为零：写 $r=|z|$，则

$$
|A(z)|=\exp(\lambda(\operatorname{Re}z-1))
\le \exp(\lambda(r-1))<r^c=|z^c|.
$$

当 $|z|=r_\star$ 时，不在正实轴的点仍满足严格的第一个不等式，故这一圆上也只可能在 $r_\star$ 一个位置有零。又因 $c/r_\star-\lambda<0$，根是简单的，

$$
D'(r_\star)=r_\star^{c-1}(c-\lambda r_\star)<0.
$$

分子不会抵消这个零：$B'(1)=c-\lambda>0$ 表明至少一个边界概率为正，而所有 $r_\star^c-r_\star^j$（$j<c$）严格正，所以 $N(r_\star)>0$。

## 2. 从一个极点读出概率的几何衰减

**命题 57.1（单点质量与尾概率的首项）。** 令

$$
C=-\frac{N(r_\star)}{r_\star D'(r_\star)}>0.
$$

存在某个 $R>r_\star$，当 $n\to\infty$ 时，

$$
\pi_n=C r_\star^{-n}+O(R^{-n}),\qquad
\mathbb P(Q\ge n)=\frac{C}{1-r_\star^{-1}}\,r_\star^{-n}+O(R^{-n}).
$$

**证明。** 上一章已经证明开单位圆内的根都抵消，$z=1$ 由 $B(1)=0$ 也抵消。这里只剩下 $r_\star$ 的简单极点，且分母的零是孤立的；取略大于 $r_\star$ 的圆，使闭圆内不再碰到其他未消去的极点。商 $N/D$ 在单位圆内与真正的概率生成函数一致，因此其在零处展开的系数仍是 $\pi_n$。在 $r_\star$ 处的首个 Laurent 项为 $N(r_\star)/[D'(r_\star)(z-r_\star)]$，正好等于 $C/(1-z/r_\star)$。减掉这一项后，余下函数在半径 $R>r_\star$ 的闭圆及其邻域解析，其系数由 Cauchy 估计为 $O(R^{-n})$。最后依次对 $n,n+1,\ldots$ 求和，两项都可按几何级数相加。∎

从反射随机游走的观点，令 $\theta_\star=\log r_\star$，则

$$
\mathbb E e^{\theta_\star(A_1-c)}
=\exp\{\lambda(e^{\theta_\star}-1)-c\theta_\star\}=1.
$$

方程是“按队长指数加权以后，一步净输入的均值效应正好抵消”。它只找出衰减速率；前面的常数 $C$ 仍然取决于边界概率。若假设 $\pi_n$ 只是某个几何律然后代入内区，会错过这个常数甚至分布本身不一定几何的事实。这里没有把近似式用于队伍只有一两件时。

## 3. 接近满负荷时，几何尾为什么变厚

设 $c$ 固定，$\lambda=c-\delta$，且 $\delta\downarrow0$。若从正实根方程观察，对任一固定 $r>1$，当 $\lambda$ 接近 $c$ 时，$c\log r-\lambda(r-1)$ 变为负值，因为 $\log r<r-1$。这迫使 $r_\star\to1$。写 $u=r_\star-1$ 后，将根方程展开并除以 $u>0$：

$$
c\left(1-\frac{u}{2}+O(u^2)\right)=c-\delta.
$$

于是 $\delta=(c/2)u+O(u^2)$，故 $r_\star-1\sim2\delta/c$，也有 $\log r_\star\sim2\delta/c$。稳定区里队伍仍有指数尾，但余量变小时指数随之变小。若要取队长门槛随 $\delta$ 一起趋于无穷，仅凭命题 57.1 的固定负载误差不能交换两个极限；需要另外控制 $C$、$R$ 和余项对负载的依赖。

## 习题

<div data-mb-exercise="ch57-ex01">

取 $c=1,\lambda=\log 2$。不使用数值求根，求出 $r_\star$ 和命题 57.1 的常数 $C$。队长超过高门槛时的首项系数又是多少（尾事件取 $Q\ge n$）？

</div>

<div data-mb-exercise="ch57-ex02">

利用命题 57.1，求 $\pi_{n+1}/\pi_n$ 与 $\mathbb P(Q\ge n+1)/\mathbb P(Q\ge n)$ 的极限。这是否意味着 $Q$ 的分布从 $n=0$ 开始就是几何分布？

</div>

<div data-mb-exercise="ch57-ex03">

固定 $c$，令 $\lambda\uparrow c$。从根方程给出 $1-1/r_\star$ 与容量余量 $\delta=c-\lambda$ 的渐近关系，并写出推导中除掉的正量。

</div>

<div data-mb-exercise="ch57-ex04">

对 $s\ge0$，精确判定平稳队长的指数矩 $\mathbb E e^{sQ}<\infty$ 的条件；尤其说明边界 $s=\log r_\star$ 是否可取。

</div>

<div data-mb-exercise="ch57-ex05">

给定 $c$，比较两条到达率不同的队列，$0<\lambda_1<\lambda_2<c$。证明用来衡量深尾的 $r_\star$ 随 $\lambda$ 增大严格减小。你的论证是否依赖边界概率？

</div>
