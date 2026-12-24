# 第二十九章　端点映射何时丢掉方向，先看最快的转圈平面

上一章给出了各个权重下的最短路径，但即使某个端点只有一条最短路，附近的路径变化也可能在端点处失去可分辨性。要精确读出这种失效，必须把初速度的各个笛卡尔分量和共同的高度乘子一起当作输入。本章在未到临界转角时求完整 Jacobian，再在临界处直接检查微分的像和核。两个计算不但给首次共轭时刻，还说明为什么相同的截止时间会对应不同数目的丢失方向。

## 29.1　以水平终点为中间变量，再求高度导数

沿用第二十七、二十八章的模型，$\beta_*=\max_j\beta_j$，最快平面指标集合为 $M$，记 $m=|M|$，$\Lambda=2\pi/\beta_*$。设 $\theta_j=\lambda\beta_j$，用 (28.1) 的 $s,C,F$，再定义
$$
A_j(\lambda)=e^{\mathrm i\theta_j/2}s(\theta_j).
$$
单位时间内从原点发出的法向族有端点映射
$$
\operatorname{Exp}(v,\lambda)=
\left((A_j(\lambda)v_j)_{j=1}^n,\
\sum_{j=1}^n\beta_j C(\theta_j)|v_j|^2\right).
\tag{29.1}
$$
这里把每个 $v_j$ 当作两个实分量，$\lambda$ 是最后一维输入，不能同时把各转角 $\theta_j$ 当作独立坐标。

**命题 29.1（严格区间内的端点 Jacobian）。** 在 $|\lambda|<\Lambda$ 内，
$$
\det D\operatorname{Exp}(v,\lambda)
=\left(\prod_j s(\theta_j)^2\right)
\sum_j\beta_j^2s(\theta_j)^2 F'(\theta_j)|v_j|^2 .
\tag{29.2}
$$
非零初速度时此值严格正，在 $\lambda=0$ 处等于 $\sum_j\beta_j^2|v_j|^2/12$。

**证明。** 先作 $(v,\lambda)\mapsto(q,\lambda)$，固定乘子后的每张水平平面是旋转加缩放，行列式因子为 $s(\theta_j)^2$。再作 $(q,\lambda)\mapsto(q,z)$，由 (28.3) 固定 $q$ 后的最后一个导数是 $\partial_\lambda Z_q=\sum_j\beta_j^2|q_j|^2F'(\theta_j)$。相乘并代 $q_j=A_jv_j$ 就给 (29.2)。其中各 $s^2>0$，而第二十八章证明了 $F'>0$，故非零初速度时行列式严格正。由 $F(\theta)=\theta/12+O(\theta^3)$ 和 $s(0)=1$ 得直线乘子的值；也可以用下面题目直接在 (29.1) 微分核对。证毕。

有趣的是在这个模型里，严格区间内不仅微分无核，而且除去零初速度后映射整段全局单射。后者来自高度方程的严格单调性，不是由局部 Jacobian 非零直接推出的。

## 29.2　到达临界时，要放弃除以弦长的坐标公式

写 $v_M=(v_j)_{j\in M}$、$v_L=(v_j)_{j\notin M}$，用 $L$ 标记其余较慢平面的集合。到 $\lambda=\epsilon\Lambda$（$\epsilon=1$ 或 $-1$）时，$A_j=0$ 对所有 $j\in M$ 成立，慢平面的 $A_j$ 仍是可逆旋转缩放。在这个时刻 (29.2) 中的 $F'$ 不能逐项直接代值；应回到光滑公式 (29.1)。

**定理 29.1（临界端点映射的秩）。** 设 $v\ne0$。在 $\lambda=\epsilon\Lambda$ 处，若 $v_M\ne0$，微分秩为 $2(n-m)+2$、余秩为 $2m-1$；其核正是只改变 $v_M$ 并垂直于 $v_M$ 的方向。若 $v_M=0$，秩为 $2(n-m)+1$、余秩为 $2m$；其核正是整个最快速度块。这里余秩是定义域维数 $2n+1$ 减去秩。

**证明。** 在慢平面仍可用 $q_L$ 来代替 $v_L$。将这些输入和对应输出的恒等块先剔除，余下需考察 $(v_M,\lambda)$ 对 $(q_M,z)$ 的微分，固定 $q_L$。由 $A_j=(e^{\mathrm i\theta_j}-1)/(\mathrm i\theta_j)$ 求导可得临界处 $A_j'(\lambda)=\epsilon/\Lambda$，故
$$
\delta q_M=\frac{\epsilon}{\Lambda}v_M\,\delta\lambda.
$$
对高度的最快块，$C(\epsilon\,2\pi)=\epsilon/(4\pi)$，因而
$$
\delta z=\frac{\epsilon}{\Lambda}\langle v_M,\delta v_M\rangle
               +\gamma\,\delta\lambda ,
\tag{29.3}
$$
其中 $\gamma$ 由固定慢弦的高度导数和最快块自身的乘子导数组成；此处内积是实 Euclidean 内积。若 $v_M\ne0$，第一份微分已经使 $\delta\lambda$ 可见，而沿 $v_M$ 的速度微分独立改变高度，所以剔除恒等块后恰秩二；核要求 $\delta\lambda=0$ 以及 $\langle v_M,\delta v_M\rangle=0$。若 $v_M=0$，$\delta q_M$ 全零，最快块自己的 $\gamma$ 项消失。剩余 $\gamma=\sum_{j\in L}\beta_j^2|q_j|^2F'(\epsilon\Lambda\beta_j)>0$，因为此时 $v_L\ne0$。故余块恰秩一，核是全部最快速度微分，且同样 $\delta\lambda=0$。两式加回恒等部分即得结论，核内慢速度也为零。证毕。

法向指数端点的首个秩降称为首次共轭时刻。从物理时间 $T$ 换到单位时间，输入变化只是同乘 $T$，为可逆的参数重标。由命题 29.1 和定理 29.1，非零 $\lambda_0$ 的第一次共轭时刻恰为 $T=\Lambda/|\lambda_0|$；直线没有有限共轭时刻。这与上一章由全局比较得到的割时一致。值得分开的是：当最快速度为零时，最短路族只有一个成员，但指数映射仍有 $2m$ 个一阶不可见方向。

## 29.3　行列式怎样趋零，能核对两种秩降差异

从正乘子侧趋临界值，令 $\delta=\Lambda-\lambda\downarrow0$。写 $\eta=\beta_*\delta$。直接微分 (28.1)，
$$
F'(\theta)=\frac{2(1-\cos\theta)-\theta\sin\theta}{4(1-\cos\theta)^2}.
$$
若 $\theta=2\pi-\eta$，分子首项是 $2\pi\eta$，分母首项是 $\eta^4$；半角正弦的首项是 $\eta/2$。由此
$$
s((\Lambda-\delta)\beta_*)\sim\delta/\Lambda,\qquad
F'((\Lambda-\delta)\beta_*)\sim \frac{2\pi}{\beta_*^3\delta^3},
$$
(29.2) 中最快平面的公共因子先产生 $(\delta/\Lambda)^{2m}$；括号内最快项若非零还贡献 $\|v_M\|^2/(\Lambda\delta)$。记 $P_L=\prod_{j\in L}s(\Lambda\beta_j)^2>0$，则对固定的 $v$，
$$
\det D\operatorname{Exp}(v,\Lambda-\delta)\sim
\begin{cases}
\displaystyle\frac{P_L\|v_M\|^2}{\Lambda^{2m+1}}\,\delta^{2m-1},
&v_M\ne0,\\[5pt]
\displaystyle\frac{P_L}{\Lambda^{2m}}
 \left(\sum_{j\in L}\beta_j^2s(\Lambda\beta_j)^2F'(\Lambda\beta_j)|v_j|^2\right)\delta^{2m},
&v_M=0,\ v_L\ne0 .
\end{cases}
\tag{29.4}
$$
两个渐近系数都由有限非零量组成；第二种情形多损失一阶。这个特定模型里的消失阶与余秩吻合，但不能反过来把一切映射行列式的消失阶直接当作余秩。若速度也随 $\delta$ 改变，则须同时追踪两个来源，不能套固定速度下的渐近式。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01" data-mb-answer="ch29-ex01-answer">

**练习 29.1（检查直线初值）。** 从 (29.1) 直接在 $\lambda=0$ 求微分和行列式。对 $\beta=(3,1)$、$|v_1|=2,|v_2|=1$ 给出具体值。

</div>

<div data-mb-exercise="ch29-ex02" data-mb-answer="ch29-ex02-answer">

**练习 29.2（两平面中的两个余秩）。** 对 $\beta=(2,1)$、$\lambda=\pi$，分别取 $v_1=(1,0)$ 或 $v_1=0$（第二种令 $v_2\ne0$）。求微分余秩，并具体描述各核向量的最快速度变化。

</div>

<div data-mb-exercise="ch29-ex03" data-mb-answer="ch29-ex03-answer">

**练习 29.3（多维球面不是几条孤立的路）。** 取 $\beta=(3,3,1)$，临界时最快速度块非零。算秩、余秩，说明核如何等于上一章固定端点最短路族球面的切空间。

</div>

<div data-mb-exercise="ch29-ex04" data-mb-answer="ch29-ex04-answer">

**练习 29.4（各平面都等权时的临界阶）。** 设所有权重为 $B>0$、$v\ne0$，将 (29.2) 化为单函数乘 $\|v\|^2$，再写 $\lambda=\Lambda-\delta$ 的首个非零阶及系数。

</div>

<div data-mb-exercise="ch29-ex05" data-mb-answer="ch29-ex05-answer">

**练习 29.5（乘子超界前最后一刻）。** 对 $\beta=(2,1)$、固定 $|v_2|=a>0$、$v_1=0$，求行列式在 $\lambda\uparrow\pi$ 时的二次项系数。若改取固定 $|v_1|=b>0$，求一阶系数。

</div>
