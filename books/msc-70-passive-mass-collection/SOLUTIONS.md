# 习题解答

## 第一章

<div data-mb-solution="mass-collection-01-static-answer" data-mb-for="mass-collection-01-static">

**1.1** 总质量为 $6$，水平动量为 $4\cdot3=12$，故 $V=2$ 米每秒。初水平动能 $4\cdot3^2/2=18$ 焦耳，末水平动能 $6\cdot2^2/2=12$ 焦耳，损失 $6$ 焦耳。命题 1.1 的损失式也给出 $4\cdot2\cdot3^2/(2\cdot6)=6$。

</div>

<div data-mb-solution="mass-collection-01-bounds-answer" data-mb-for="mass-collection-01-bounds">

**1.2** $V=\lambda v+(1-\lambda)w$，其中 $\lambda=m/(m+a)\in(0,1)$。若 $v<w$，则 $V-v=(1-\lambda)(w-v)>0$ 且 $w-V=\lambda(w-v)>0$；若 $v>w$ 交换角色，若 $v=w$ 直接得 $V=v$。算例 $V=(3(-2)+6)/4=0$，损失 $3\cdot1\cdot 8^2/(2\cdot4)=24$ 焦耳。

</div>

<div data-mb-solution="mass-collection-01-orders-answer" data-mb-for="mass-collection-01-orders">

**1.3** 先收集速度 $0$ 的成员时，合并速度为 $1$，损失为 $(2-0)^2/4=1$；再收集速度 $4$ 的成员，损失为 $2(1-4)^2/(2\cdot3)=3$，最终速度 $(2+0+4)/3=2$。交换顺序，先收集速度 $4$ 的成员时，合并速度 $3$、损失 $1$；再收集速度 $0$ 的成员时，损失 $2(3-0)^2/(2\cdot3)=3$。两个顺序均得总损失 $4$。全体平均速度为 $2$，加权方差式给出 $((0-2)^2+(2-2)^2+(4-2)^2)/2=4$。本题由于初始组速度正好对称，交换两次收集的损失序列也相同；正文的另一算例表明一般并不如此。

</div>

<div data-mb-solution="mass-collection-01-frame-answer" data-mb-for="mass-collection-01-frame">

**1.4** 设 $M=\sum m_i$，$P=\sum m_i u_i$，$K=\tfrac12\sum m_i u_i^2$。新总动量为 $P'=P-cM$，平均速度为 $\bar u'=\bar u-c$，所以 $(u_i-c)-\bar u'=u_i-\bar u$，损失不变。新总水平动能为
$$
K'=\frac12\sum_i m_i(u_i-c)^2=K-cP+\frac{Mc^2}{2}.
$$
适用给定正总质量，不要求总动量为零。

</div>

<div data-mb-solution="mass-collection-01-optim-answer" data-mb-for="mass-collection-01-optim">

**1.5** 将 $u_i-z=(u_i-\bar u)+(\bar u-z)$ 代入平方和。交叉项为 $(\bar u-z)(\sum m_i u_i-M\bar u)=0$。所以
$$
Q(z)=D+\frac M2(z-\bar u)^2
$$
由 $M>0$ 得唯一极小点 $z=\bar u$，极小值为 $D$。$n=0$ 时仍有 $M=m_0>0$，极小值 $0$，唯一极小点是 $u_0$。

</div>

## 第二章

<div data-mb-solution="mass-collection-02-constant-answer" data-mb-for="mass-collection-02-constant">

**2.1** $m=3+2t$，$v=6/(3+2t)$，$K=18/(3+2t)$。在一秒时质量 $5$ 千克、速度 $6/5$ 米每秒、水平动能 $18/5$ 焦耳。初动能 $6$ 焦耳，损失 $6-18/5=12/5$。瞬时损失为 $rv^2/2=36/(3+2t)^2$，积分为
$$
\int_0^1\frac{36}{(3+2t)^2}\,dt
=\left[-\frac{18}{3+2t}\right]_0^1=\frac{12}{5}.
$$

</div>

<div data-mb-solution="mass-collection-02-moving-grain-answer" data-mb-for="mass-collection-02-moving-grain">

**2.2** 动量 $2+4t$，质量 $2+t$，速度
$$
v(t)=4-\frac6{2+t},\qquad \dot v(t)=\frac6{(2+t)^2}>0.
$$
两秒时速度 $5/2$，末动能 $4(5/2)^2/2=25/2$。初动能 $1$，入流动能率 $4^2/2=8$，两秒共 $16$，故损失 $1+16-25/2=9/2$ 焦耳。亦可由 $\int_0^2 18/(2+t)^2\,dt=9/2$ 核对。

</div>

<div data-mb-solution="mass-collection-02-no-collection-answer" data-mb-for="mass-collection-02-no-collection">

**2.3** $m=2$，$P=-2+4t$，故 $v=-1+2t$；首末速度分别为 $-1,1$，水平动能均为 $1$ 焦耳，净变化为零。外力功 $\int_0^1 4(-1+2t)\,dt=[-4t+4t^2]_0^1=0$，入流动能和相对损失均为零（因为 $r=0$）。在速度改变符号前外力先做负功，之后做正功。这也说明净功为零并不要求每时刻的功率为零。

</div>

<div data-mb-solution="mass-collection-02-zero-loss-answer" data-mb-for="mass-collection-02-zero-loss">

**2.4** 若 $D=0$，连续非负函数 $r(w-v)^2$ 恒为零。因严格 $r>0$，有 $w=v$。当 $F=0$，速度方程给出 $m\dot v=0$，正质量保证 $\dot v=0$，故 $w=v=v_0$。反过来若 $w=v_0$ 且 $F=0$，从速度公式得 $v=v_0$，损失为零。若 $r\ge0$ 但可为零，$w$ 在没有收集发生的开区间可以任意改变而不影响动量与损失。例如整个观察期 $r=0$ 时，$v=v_0$，任意连续 $w$ 都给零损失。

</div>

<div data-mb-solution="mass-collection-02-square-answer" data-mb-for="mass-collection-02-square">

**2.5** $M=2$，总动量 $\int_0^1 t\,dt=1/2$，所以 $V=1/4$。初动能为零，入流动能为 $\tfrac12\int_0^1 t^2\,dt=1/6$，末动能为 $2(1/4)^2/2=1/16$，损失为 $1/6-1/16=5/48$。用定理 2.3，
$$
D=\frac12\left(\frac14\right)^2+
   \frac12\int_0^1(t-\tfrac14)^2\,dt
 =\frac1{32}+\frac12\left(\frac13-\frac14+\frac1{16}\right)
 =\frac5{48}.
$$
改成恒定 $w=1/2$，总质量与总动量均不变，末动能仍为 $1/16$，但入流动能变为 $1/8$，所以损失为 $1/8-1/16=1/16$，与 $5/48$ 不同。水平动能流率包含速度的平方，不只由速度的一阶平均决定。

</div>
