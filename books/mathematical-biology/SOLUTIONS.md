# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由式 (1.2)，$x_1=(24,4)^{\mathsf T}$。此时 $q=bs=\tfrac12$，而 $6=2\cdot3$，$7=2\cdot3+1$。由命题 1.2 的奇偶公式，
$$
x_6=\frac18 x_0=\begin{pmatrix}3\\1\end{pmatrix},
\qquad
x_7=\frac18 x_1=\begin{pmatrix}3\\[2pt]\tfrac12\end{pmatrix}.
$$
因此 $T_6=4$，$T_7=\tfrac72$。由于 $0<q<1$，命题 1.3 给出 $T_n\to0$。这里的 $\tfrac12$ 和 $\tfrac72$ 是用平均贡献算得的模型量，而不是实际清点的整数记录。取整会改变递推所得的状态，因而不应在计算中取整。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 式 (1.2) 是由矩阵乘法得到的，系数为零时仍可使用。连续代入两次，对任意整数 $n\ge0$ 有
$$
u_{n+2}=b v_{n+1}=bs\,u_n=0,\qquad
v_{n+2}=s u_{n+1}=sb\,v_n=0.
$$
所以每个 $n\ge2$ 都有 $x_n=0$。第一步则是 $x_1=(bv_0,su_0)^{\mathsf T}$。

- 若 $b=s=0$，则所有非负初值都满足 $x_1=0$。
- 若 $b=0$、$s>0$，则第一栏为零，而第二栏为零当且仅当 $u_0=0$。
- 若 $s=0$、$b>0$，则第二栏为零，而第一栏为零当且仅当 $v_0=0$。

这三种情况覆盖了非负系数下 $bs=0$ 的全部可能。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 由命题 1.1，各时刻的两个分量都非负。因此若 $b\ge1$、$s\ge1$，式 (1.5) 右端的两项都非负，所有初值都给出不减的总量序列。反过来，若所有初值都满足所要求的不等式，就可以在 $n=0$ 分别检验 $(1,0)^{\mathsf T}$ 和 $(0,1)^{\mathsf T}$。这时的差额分别为 $s-1$ 和 $b-1$，都必须非负。故充要条件是 $b\ge1$ 且 $s\ge1$。

若要求对所有初值都有 $T_{n+1}\le T_n$，同样两个初值迫使 $s-1$ 和 $b-1$ 都非正。反过来，若 $b\le1$、$s\le1$，每个时刻式 (1.5) 的两项都非正，因而这两个条件也充分。

若两种条件都不满足，则 $b,s$ 中一个严格大于 $1$，另一个严格小于 $1$。记较大者为 $a$，较小者为 $d$。若 $a=b$，取 $x_0=(0,1)^{\mathsf T}$；若 $a=s$，取 $x_0=(1,0)^{\mathsf T}$。由式 (1.2) 和命题 1.2，两种取法都给出 $T_0=1$、$T_1=a$、$T_2=ad$，所以先升后降。再令 $q=ad>0$。由命题 1.3 的两步关系，对每个整数 $k\ge0$，
$$
T_{2k+1}-T_{2k}=q^k(a-1)>0,\qquad
T_{2k+2}-T_{2k+1}=q^k(ad-a)<0.
$$
因此同样的升降次序会一直重复。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 由命题 1.1，非零初值在每个时刻都给出正总量，因而 $p_n$ 总有定义。命题 1.2 给出 $u_{n+2}=bs\,u_n$ 和 $T_{n+2}=bs\,T_n$。相除后得到 $p_{n+2}=p_n$。

因此份额恒定当且仅当 $p_1=p_0$。由式 (1.2)，这等价于
$$
\frac{bv_0}{bv_0+su_0}=\frac{u_0}{u_0+v_0}.
$$
两个分母都为正。交叉相乘并消去两边相同的 $bu_0v_0$，得到 $bv_0^2=su_0^2$。因为两个初始分量非负，这又等价于 $u_0=\sqrt{b/s}\,v_0$。在非零初值下，此时必有 $v_0>0$，所以所求初值恰为
$$
x_0=t\begin{pmatrix}\sqrt{b/s}\\1\end{pmatrix},\qquad t>0.
$$
对这些初值，$bv_0=\sqrt{bs}\,u_0$ 且 $su_0=\sqrt{bs}\,v_0$，故 $Lx_0=\sqrt{bs}\,x_0$。每再应用一次 $L$，就多乘一个 $\sqrt{bs}$：若 $x_n=(\sqrt{bs})^n x_0$，则 $Lx_n=(\sqrt{bs})^n Lx_0=(\sqrt{bs})^{n+1}x_0$。从 $n=0$ 归纳并将两分量相加，得到 $T_{n+1}=\sqrt{bs}\,T_n$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。**

1. 直接相乘可得
   $$
   A_r^2=\begin{pmatrix}bs&br\\sr&bs+r^2\end{pmatrix}
   =bs\,I_2+rA_r.
   $$
   因而 $y_{n+2}=A_r^2y_n=bs\,y_n+rA_r y_n=bs\,y_n+r y_{n+1}$，对每个整数 $n\ge0$ 成立。

2. 当 $r=0$ 时，第 1 问给出所求关系，取 $c=bs$ 即可。用任意非零初值在 $n=0$ 检验可知，此时只能取 $c=bs$。当 $r>0$ 时，取 $y_0=(0,1)^{\mathsf T}$。由上面算出的 $A_r^2$，$y_2$ 的第一分量是 $br>0$，而 $c y_0$ 的第一分量对任何 $c$ 都是零。故只有 $r=0$ 符合要求。

3. 记 $S_n$ 为 $y_n$ 两个分量之和。将第 1 问的两栏相加，并使用 $bs=1$，可得
   $$
   S_{n+2}=S_n+r S_{n+1}.
   $$
   对于非负且非零的初值，$S_0>0$。若 $y_0=(u_0,v_0)^{\mathsf T}$，则 $S_1=su_0+(b+r)v_0>0$，因为两个系数都为正，且至少一个初始分量为正。令 $m=\min\{S_0,S_1\}>0$。若相邻两项都至少为 $m$，递推式给出的下一项也至少为 $m$；从前两项归纳，得到所有 $S_n\ge m$。因此
   $$
   S_{n+2}-S_n=rS_{n+1}\ge rm>0.
   $$
   分别沿偶数时刻和奇数时刻累加此不等式，得到 $S_{2k}\ge S_0+krm$ 和 $S_{2k+1}\ge S_1+krm$。两条下界都趋于无穷，所以不论时刻的奇偶，只要足够晚，总量就会超过任意给定的正数。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 第一套坐标记为 $(t,x)$。按式 (2.2) 前的换算，$r=\rho T_*=\log 3$，$K=C/N_*=3$，$x(0)=1$。故初值问题为
$$
\frac{dx}{dt}=(\log 3)x(1-x/3),\qquad x(0)=1.
$$
第二套坐标记为 $(\sigma,y)$。同样换算得 $r=2\log 3$，$K=2$，$y(0)=2/3$，故初值问题为
$$
\frac{dy}{d\sigma}=(2\log 3)y(1-y/2),\qquad y(0)=2/3.
$$
在同一物理时刻，$\sigma=t/2$，密度的无量纲数值也由 $x$ 变为 $30x/45$，所以 $y(\sigma)=\frac23 x(2\sigma)$。这正是命题 2.6 中取 $a=2/3$、$b=1/2$ 的变换。

第八日末对应 $t=2$ 和 $\sigma=1$。由命题 2.3，
$$
x(2)=\frac{3}{1+2\cdot 3^{-2}}=\frac{27}{11},
\qquad
y(1)=\frac{2}{1+2\cdot 3^{-2}}=\frac{18}{11}.
$$
分别乘以参考密度三十和四十五，两种算法都给出每平方米 $\frac{810}{11}$ 株。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 若 $x_0=0$ 或 $x_0=K$，由命题 2.3，解恒为 $x_0$。此时若 $L=x_0$，每个 $t\ge 0$ 都满足；否则没有满足的时刻。

若 $0<x_0<K$，命题 2.3 给出严格递增性、上界 $K$ 和极限 $K$。因此恰在 $L\in[x_0,K)$ 时有一个满足的时刻：$L=x_0$ 时取 $t=0$；若 $x_0<L<K$，先由极限找到一个使 $x(t)>L$ 的时刻，再由连续性得到中间的到达时刻，严格递增性保证它唯一。若 $x_0>K$，解严格递减到 $K$ 且不等于 $K$。同理，恰在 $L\in(K,x_0]$ 时有一个满足的时刻。两个区间之外均无解。

在上述两种非平衡且可达的情形，$L>0$、$L\ne K$。由式 (2.3)，
$$
(K/x_0-1)e^{-rt}=K/L-1,
\qquad
t=\frac1r\log\left(\frac{K/x_0-1}{K/L-1}\right).
$$
可达条件保证分子与分母同号，且分子的绝对值不小于分母的绝对值，所以所得时刻非负。当 $L=x_0$ 时，这个式子也给出 $t=0$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 由命题 2.3 的式 (2.4)，对任意 $K>0$，
$$
\frac1{X_K(t)}=\frac{e^{-rt}}{x_0}+\frac{1-e^{-rt}}{K},
\qquad
\frac1{E(t)}=\frac{e^{-rt}}{x_0}.
$$
当 $t>0$ 时，$1-e^{-rt}>0$。因为 $1/K_1>1/K_2>0$，所以
$$
\frac1{X_{K_1}(t)}>\frac1{X_{K_2}(t)}>\frac1{E(t)}>0.
$$
取倒数得到 $X_{K_1}(t)<X_{K_2}(t)<E(t)$。在 $t=0$ 时三者都等于 $x_0$。

固定任一有限的 $t\ge 0$，当 $K\to+\infty$ 时，倒数式的第二项趋于零，第一项保持为正。因此 $X_K(t)\to x_0e^{rt}$。这里固定的是观察时刻；这并不改变固定有限 $K$ 后、令 $t\to+\infty$ 所得到的极限 $K$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 命题 2.3 的倒数推导可以在任何包含 $0$ 的正解区间上使用，包括负时间。令 $D(t)=1+(K/x_0-1)e^{-rt}$。在包含 $0$ 且 $D>0$ 的区间上，$x=K/D$ 是正解：初值为 $x_0$，而 $D'=-r(D-1)$ 给出
$$
(K/D)'=\frac{Kr(D-1)}{D^2}=r(K/D)\bigl(1-(K/D)/K\bigr).
$$
右端是关于 $x$ 的多项式，所以定理 2.2 保证这个解与任何经过同一初值的解在共同区间上一致。

若 $0<x_0\le K$，则 $K/x_0-1\ge 0$，故 $D(t)\ge 1$ 对每个实数 $t$ 成立。最大区间为 $\mathbb R$。

若 $x_0>K$，令 $c=1-K/x_0$，则 $0<c<1$，且 $D(t)=1-ce^{-rt}$。分母为正恰好等价于 $t>t_-$，其中
$$
t_-=\frac{\log c}{r}=\frac{1}{r}\log\left(1-\frac K{x_0}\right)<0.
$$
当 $t$ 从右侧趋于 $t_-$ 时，$D(t)$ 趋于零而保持为正，故 $x(t)=K/D(t)\to+\infty$。任何越过 $t_-$ 的实值可微延拓都必须在这一点连续并有有限值，这与右侧极限矛盾。因此最大正解区间为 $(t_-,+\infty)$，而且不能作为实值解延过左端点。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 把两个阶段的更新式相加，得到
$$
S_{n+1}=pJ_n+(b+q)A_n.
$$
若所求的 $F$ 存在，取初值 $(J_0,A_0)=(1,0)$ 和 $(0,1)$。两者的初始总量都是一，但下一步总量分别是 $p$ 和 $b+q$，所以必须有 $p=b+q$。

反过来，若 $p=b+q$，则对任意非负初值和每一步都有 $S_{n+1}=p(J_n+A_n)=pS_n$，因而 $F(S)=pS$ 可行。任意 $S\ge 0$ 都可由初值 $(S,0)$ 实现，所以这个 $F$ 是唯一的；$p=0$ 的情形也包含在内。

若 $p\ne b+q$，前面两种初始组成已经给出了同一总量对应两个不同的下一步总量。在同一密度尺度和同一时间步长下，用固定的 $r,K>0$ 代入逻辑斯蒂模型，两种组成会给出同一正初值。由命题 2.3，该初值只有一条解曲线，因而只能给出一个步末总量，不能同时匹配两者。

</div>

<div data-mb-solution="ch02-ex06-answer" data-mb-for="ch02-ex06">

**练习 2.6 解。** 倒数为 $1/4,3/8,7/16$，相邻增量是 $1/8$ 和 $1/16$，故 $q=1/2$。于是 $\kappa=(3/8-(1/2)(1/4))/(1-1/2)=1/2$。两个范围条件都满足，所以 $r=\log 2$、$K=2$。下一个倒数增量为 $(1/2)(1/16)=1/32$，累加得到 $z_3=15/32$，预测密度为 $32/15$。初始密度超过承载量，预测仍从上方趋近于二。

</div>

<div data-mb-solution="ch02-ex07-answer" data-mb-for="ch02-ex07">

**练习 2.7 解。** 对头两次记录取 $q=1/2$，则 $\kappa=(3/4-1/2)/(1-1/2)=1/2$，对应 $r=\log 2$ 和 $K=2$。要求第三次也精确一致时，增量依次为 $-1/4$ 和 $-3/16$，迫使 $q=3/4$。代入得 $\kappa=0$，所以任何有限正承载量都无法同时解释三次记录。指数模型 $x'=rx$ 的倒数满足 $z_{j+1}=e^{-r}z_j$；这里三个倒数的逐项比均为 $3/4$，故取 $r=\log(4/3)$。

</div>

<div data-mb-solution="ch02-ex08-answer" data-mb-for="ch02-ex08">

**练习 2.8 解。** 精确记录的增量为 $-1/4,-1/8$，给 $q=1/2$、$r=\log 2$、$K=2$。中间读数改成 $31/40$ 后，两步为 $-9/40,-6/40$，所以 $\widetilde q=2/3$、$\widetilde r=\log(3/2)$，且
$$
\widetilde\kappa=\frac{31/40-2/3}{1-2/3}=13/40,\qquad \widetilde K=40/13.
$$
比例误差为 $1/6$。因 $|d|=1/4>2\eta=1/20$，式 (2.7) 的上界是 $(1/20)(3/2)/(1/4-1/20)=3/8$，确实覆盖该误差。

第二组精确记录的两步是 $-1/100,-1/200$，仍对应 $q=1/2$、$K=2$。加入误差后，中间读数变成 $107/200$，两步分别为 $3/200$ 和 $-6/200$，比值为 $-2$。这组记录不符合命题 2.9 的正参数条件。第二组的第一步原来只变化 $1/100$，读数误差已足以改变它的符号。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** $1-\alpha\beta=5/6$，由 (3.2) 得 $(x_*,y_*)=(4/5,3/5)$。内部 Jacobian 的迹为 $-4/5-2(3/5)=-2$，行列式为 $2(4/5)(3/5)(5/6)=4/5$，所以特征值为 $-1\pm1/\sqrt5$。在 $(1,0)$ 处，两根为 $-1,\rho(1-\beta)=1$；在 $(0,1)$ 处，两根为 $1-\alpha=2/3,-2$。这先说明内部平衡的线性化两方向都衰减。任意严格正初值都趋于它的全局结论，则由定理 3.2 的耗散量证明，因为两个竞争系数都小于 $1$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 两个增长因子此时相同，$\frac{d}{dt}\log x=1-x-y$、$\frac{d}{dt}\log y=\rho(1-x-y)$，相减得不变量，等价于 $y=Kx^\rho$，其中 $K=y(0)/x(0)^\rho>0$。对 $S=x+y$ 有
$$
(S-1)'=-(x+\rho y)(S-1).
$$
所以 $S-1$ 不变号且其绝对值不增，从而 $S\ge\min\{S(0),1\}>0$。由 $x+\rho y\ge\min\{1,\rho\}S$，上式的积分因子给 $|S-1|$ 指数趋零。极限在 $x+y=1$ 上，并仍满足 $y=Kx^\rho$。$x\mapsto x+Kx^\rho$ 从 $0$ 严格增至无穷，方程 $x+Kx^\rho=1$ 有唯一正根。又 $S=x+Kx^\rho\to1$，其连续反函数保证 $x,y$ 确实趋到这一个点而不是沿平衡线游走。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 设 $u=x-x_*,v=y-y_*$，在这个例子 $x_*=y_*=2/3$。直接求导得
$$
\dot{\widetilde V}=-u^2-36v^2-\tfrac{37}{2}uv,
$$
因为交叉项的系数是 $\alpha+\rho\beta=1/2+18=37/2$。取 $v=1/36,u=-6v$，两个密度仍严格正，但 $\dot{\widetilde V}=39v^2>0$。定理 3.2 控制的是按 $\beta,\alpha/\rho$ 加权后的 $V$ 而非 $\widetilde V$；某个选得不合适的量在一小段时间上升，不否定解最终趋于共存点。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 令 $S=x+y$，取 $m=\min\{1,\rho\}>0$、$K=\max\{1,\rho,\alpha+\rho\beta\}>0$。方程给
$$
S'\ge mS-KS^2 ,
$$
因负的二次项之和 $x^2+\rho y^2+(\alpha+\rho\beta)xy$ 至多为 $K(x+y)^2$。故 $S\ge s_0=\min\{S(0),m/K\}>0$。又令 $b=\min\{\beta-1,1-\alpha\}>0$，则
$$
(\rho^{-1}\log y-\log x)'\le-b S\le-bs_0.
$$
积分并指数化得 $y(t)\le y(0)x(0)^{-\rho}\,x(t)^\rho e^{-\rho b s_0t}$。$x$ 有界，所以 $y\to0$。对任意足够小 $\epsilon>0$，充分晚时 $\alpha y\le\epsilon$，从而 $x(1-\epsilon-x)\le\dot x\le x(1-x)$。标量比较给 $\liminf x\ge1-\epsilon$、$\limsup x\le1$。令 $\epsilon\downarrow0$，即得到 $(x,y)\to(1,0)$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 以 $p=1/(1+a)$ 记内部平衡坐标，Jacobian 为 $-p\begin{pmatrix}1&a\\a&1\end{pmatrix}$。同向 $(1,1)$ 上的特征值是 $-p(1+a)=-1$，反向 $(1,-1)$ 上是 $-p(1-a)=(a-1)/(a+1)>0$。对角线是非线性模型的精确不变线，在其上正解由单个 logistic 方程趋向共存点；命题 3.3 又表明任何严格正的非对角初值，根据差值符号走向一侧的独占状态。这里能认出整条分界，是因为对称模型的差值方程保持符号，单凭一个局部特征向量不够。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 写初始总量 $N_0=x_{0,1}+x_{0,2}>0$ 与差 $\Delta_0=x_{0,1}-x_{0,2}$。两式相加给 $N_{t+1}=3N_t$，相减给 $\Delta_{t+1}=\Delta_t$。所以 $N_t=3^tN_0$、$\Delta_t=\Delta_0$，第一阶段份额为
$$
\frac{x_{t,1}}{N_t}=\frac12+\frac{\Delta_0}{2N_0}3^{-t}.
$$
取 $v=(1,1)^{\mathsf T}$、$\lambda=3$，有 $S_1=A/3$，本原幂可取 $p=1$；其最小条目为 $1/3$，故 $\theta=1-2/3=1/3$。在这个对称例子，份额误差每轮乘 $1/3$ 的确切结果与一般界的因子一致。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** $A$ 有一个零项，而 $A^2=\begin{pmatrix}1&1\\1&2\end{pmatrix}>0$，所以最小 $p=2$。正特征值 $\lambda$ 满足 $\lambda^2-\lambda-1=0$，取 $(1+\sqrt5)/2$；$v=(1,\lambda)^{\mathsf T}$，阶段份额趋于 $(1,\lambda)^{\mathsf T}/(1+\lambda)$。以 $D=\operatorname{diag}(1,\lambda)$，
$$
S_1^2=\lambda^{-2}D^{-1}A^2D
=\begin{pmatrix}\lambda^{-2}&\lambda^{-1}\\
                 \lambda^{-3}&2\lambda^{-2}\end{pmatrix}.
$$
$\lambda>1$，最小条目为 $\lambda^{-3}$，故每两轮的证明给出收缩因子 $1-2/\lambda^3$。这是用最小条目得到的统一上界，不必是这个矩阵对每种初值的准确振幅比。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 因 $A^2=4I$，对第一种初值，偶轮 $2k$ 为 $(4^k,0)^{\mathsf T}$，奇轮 $2k+1$ 为 $(0,4^k)^{\mathsf T}$，总量先乘 $1$、再乘 $4$，阶段份额不收敛。第二种初值满足 $A(2,1)^{\mathsf T}=2(2,1)^{\mathsf T}$，故偶轮为 $4^k(2,1)^{\mathsf T}$，奇轮为 $2\cdot4^k(2,1)^{\mathsf T}$；总量每轮乘 $2$，份额从开始起就是 $(2/3,1/3)$。存在一个保持比例的正特征向量，并不意味着任意初值都趋向这个比例。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 取 $Av_A=\lambda_Av_A$、$w_B^{\mathsf T}B=\lambda_Bw_B^{\mathsf T}$ 的严格正向量。因 $B-A$ 非负，
$$
(\lambda_B-\lambda_A)w_B^{\mathsf T}v_A=w_B^{\mathsf T}(B-A)v_A\ge0 .
$$
左侧的配对因子为正，故 $\lambda_B\ge\lambda_A$。如果至少一个条目 $B_{ij}-A_{ij}>0$，右侧的和中对应项 $(w_B)_i(B_{ij}-A_{ij})(v_A)_j$ 严格正，其他项不负，故倍率严格增加。这只是固定非负矩阵的比较，不要求两组阶段比例相同。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 例题给 $v=(2,1,1)^{\mathsf T}$、$w=(1,2,4)^{\mathsf T}/8$。两初值分别与 $w$ 配对得到 $1/8$ 和 $1/2$。因此由 (4.1)，
$$
2^{-t}A^t x_0\to\tfrac18(2,1,1)^{\mathsf T},\qquad
2^{-t}A^t\widetilde x_0\to\tfrac12(2,1,1)^{\mathsf T}.
$$
两组修正后的总量分别趋于 $4/8=1/2$ 和 $4/2=2$，消去共同的 $2^t$，第一组总量除以第二组总量趋于 $1/4$。因此报告长期比例和长期增长倍率之外，若还关心两组的总量比，就要保留初值通过左向量留下来的常数。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** $A^2=\begin{pmatrix}3&2\\1&2\end{pmatrix}>0$，所以可用本原情形。逐项相乘验证 $Av=2v$、$w^{\mathsf T}A=2w^{\mathsf T}$，其中 $v=(2,1)^{\mathsf T}$、$w=(1,1)^{\mathsf T}/3$，且 $w^{\mathsf T}v=1$。正向量给的倍率即 $\lambda=2$。把 $w_iv_j$ 和 $a_{ij}w_iv_j/\lambda$ 分别排成表，得到
$$
\begin{pmatrix}2/3&1/3\\2/3&1/3\end{pmatrix},
\qquad
\begin{pmatrix}1/3&1/3\\1/3&0\end{pmatrix}.
$$
弹性的两种边际和都为 $(2/3,1/3)$，等于逐项乘积 $(w_iv_i)_i$，总和为 $1$。右下条目的正单位灵敏度指从零增加该项的右导数，不是对现有零值作相对放大。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 因 $D_\eta$ 可逆，$A_\eta$ 与 $A$ 相似，即便计数坐标改了，特征值也没有改变。另一方面，矩阵第 $(i,j)$ 项为 $a_{ij}e^{\eta(d_i-d_j)}$，故式 (5.1) 除以 $\lambda$ 给
$$
\left.\frac d{d\eta}\log\lambda(A_\eta)\right|_0
=\sum_{i,j}e_{ij}(d_i-d_j)
=\sum_i d_iw_iv_i-\sum_j d_jw_jv_j=0 .
$$
最后一步用到了弹性的行、列边际相同。相似变换对应的状态是 $\tilde x=D_\eta x$；第 $j$ 阶段的输入尺度和第 $i$ 阶段的输出尺度同时换掉，不是实际把其中一个转移单独增强。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 只改左上角，式 (5.1) 给右导数 $w_1v_1=(1/5)\cdot2=2/5$。特征方程为 $(\lambda-\eta)(\lambda-1/2)=3/2$；微分后有
$$
(2\lambda-\eta-1/2)\lambda'=\lambda-1/2 .
$$
在 $\eta=0,\lambda=3/2$ 时右边为 $1$、左边系数为 $5/2$，仍得 $2/5$。弹性定义考察把原条目乘一个比例因子，原条目为零时这没有改动；本题是把它加上正数量，二者不是同一个扰动。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 因为 $b_\eta s_\eta=3/2$ 且 $p=1/2$ 固定，特征方程 $\lambda^2-p\lambda-b_\eta s_\eta=0$ 完全未变，正根始终为 $3/2$。右向量的第一行满足 $\lambda v_1=b_\eta v_2$，所以 $v_1/v_2=2e^\eta$，随 $\eta$ 变化。弹性读出的 $\log\lambda$ 导数为 $(2/5)\cdot1+(2/5)\cdot(-1)=0$，与精确式一致。这个例子中长期倍率不变，阶段组成仍变了。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 逐项有 $e^{-\delta}A\le B\le e^\delta A$。与 $A$ 相同的正条目模式保证 $B$ 本原：若 $A^p>0$，乘积的每个正条目至少有一条全为正的长度 $p$ 乘积项，这些项在 $B^p$ 仍正。由练习 4.4 的比较和标量缩放，
$$
e^{-\delta}\lambda(A)\le\lambda(B)\le e^\delta\lambda(A).
$$
两端取对数就是所要的界。若所有正条目都乘 $e^\delta$，则 $B=e^\delta A$，后一个不等式取等；统一乘 $e^{-\delta}$ 则前一个取等。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 以任一周期开始的数量为 $1$，第一、第二次更新后依次为 $2$ 和 $2/3$，第三次更新后是 $(2/3)(3/2)=1$。所以跨整周期及折算到每轮的倍率都为 $1$；相位内数量仍在变化。每轮用算术平均则给 $(2+1/3+3/2)/3=23/18>1$，即把没有长期增长的模型改成了有增长的模型。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 整周期矩阵为 $BA=\begin{pmatrix}3&2\\4&3\end{pmatrix}$，正右向量可取 $v=(1,\sqrt2)^{\mathsf T}$，其倍率是 $3+2\sqrt2$。周期起点阶段比为 $1/\sqrt2$；应用 $A$ 后，右向量变为 $(2+\sqrt2,1+\sqrt2)^{\mathsf T}$，阶段比为 $\sqrt2$。这两个比是式 (6.2) 的极限，不要求初值已经处于该相位组成。每轮折算倍率为 $\sqrt{3+2\sqrt2}=1+\sqrt2$。平均矩阵 $\begin{pmatrix}3/2&1\\1&3/2\end{pmatrix}$ 的正向量 $(1,1)^{\mathsf T}$ 给倍率 $5/2$，不等于 $1+\sqrt2$，且其稳定组成不再按相位轮换。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 若 $MNz=\alpha z$、$\alpha\ne0$ 且 $z\ne0$，则 $Nz\ne0$，并且 $NM(Nz)=\alpha Nz$。反向交换 $M,N$ 即得非零特征值集合相同，可在复数域上使用此论证。如果集合为空，两者谱半径都为零。把任一连续的季节块从乘积的一端挪到另一端，是交换两个方阵块，故循环移动保留谱半径。

但直接算有
$$
CBA=\begin{pmatrix}11&8\\7&5\end{pmatrix},\qquad
BCA=\begin{pmatrix}7&5\\10&7\end{pmatrix}.
$$
两矩阵行列式皆为 $-1$，迹依次为 $16,14$，正特征值依次为 $8+\sqrt{65}$ 和 $7+\sqrt{50}$。负特征值的绝对值均小于相应正根，故两数就是不同的谱半径。次序 $(A,B,C)$ 和 $(A,C,B)$ 不是同一周期的起点移动。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 有 $\mathbb E\log G_1=p(2\log2)+(1-p)(-\log2)=(3p-1)\log2$，所以典型轨迹的指数增长率严格为正当且仅当 $p>1/3$。又 $\mathbb E G_1=4p+(1-p)/2=(1+7p)/2$，故期望的指数增长率严格为正当且仅当 $p>1/7$。因此在开区间 $(1/7,1/3)$，平均增长而典型衰减；两个端点中各有一个指数为零。

若 $A$ 每列和为 $1$，它每轮不改确定部分的总量。设 $K_t$ 为前 $t$ 轮取到 $4$ 的次数，则 $K_t$ 服从参数 $(t,p)$ 的二项分布，并且 $N_t/N_0=4^{K_t}(1/2)^{t-K_t}=2^{3K_t-t}$。于是
$$
\mathbb P(N_t>N_0)=\sum_{k=\lfloor t/3\rfloor+1}^t\binom tk p^k(1-p)^{t-k}.
$$
当 $p=0$ 或 $1$ 时，可直接用二项分布的退化情形分别读作 $0$ 和 $1$；这里阈值是严格大于，不能把恰好 $3K_t=t$ 的情形也算进去。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 矩阵相乘得到 $Av=(2,4)^{\mathsf T}=2v$，$Bv=(1/2,1)^{\mathsf T}=v/2$。因 $x_0>0$ 逐项成立，设 $\alpha=\min_i(x_{0i}/v_i)>0$、$\beta=\max_i(x_{0i}/v_i)$。对任意一次选中的矩阵，非负性保留逐项不等式。于是反复乘得
$$
\alpha\left(\prod_{j=1}^t g_j\right)v\le x_t\le
\beta\left(\prod_{j=1}^t g_j\right)v ,
$$
其中 $g_j=2$ 或 $1/2$ 对应本轮矩阵的选择。两侧求和、取对数再除以 $t$，与 $t^{-1}\sum_j\log g_j$ 的差被趋零的常数除以 $t$ 夹住。强大数定律给几乎必然极限 $(\log2+\log(1/2))/2=0$。只用了共同正向量和顺序保持，不要求两个矩阵是比例倍数，也没据此断言阶段比例收敛。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 正平衡 $K=1$。起始倒数为四，(7.2) 给 $1/x_n=1+3\cdot2^{-n}$；故 $x_1=2/5$、$x_3=8/11$，从下向上趋一。若 $x_0=2$，倒数为 $1-2^{-(n+1)}$，从 $1/2$ 上升到一，原序列便从二下降到一。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** $x_n=1/(3+2n)$。严格小于 $1/100$ 等价于 $3+2n>100$，最小整数解是 $n=49$。比值 $x_{n+1}/x_n=(3+2n)/(5+2n)$ 随 $n$ 趋一，并不是固定的几何缩小率；临界正好失去了那个与时间无关的指数倍率。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 三种参数的正平衡都在同一个 $K$。$r=3/2$ 的乘子是 $-1/2$，局部为交替衰减；$r=2$ 的乘子是 $-1$，单独不能判定，但二步展开出 $-\tfrac43 z^3$ 的修正，故仍局部吸引；$r=5/2$ 的乘子是 $-3/2$，局部排斥。改变的是对平衡的响应，不是平衡的位置。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** $1/x_n=2^n(1+\sum_{k=0}^{n-1}2^{-k})=2^n(3-2^{1-n})$，所以 $x_n=2^{-n}/(3-2^{1-n})$、$2^n x_n\to1/3$。在 $n=0$ 时括号为一，复核初值。初值与反馈参数都会改变最终前因子，不能只列出倍率二分之一。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** (7.3) 在一处导数 $-1/2$，取小区间使 $-3/4<F'(x)<-1/4$。由中值定理，每步非零偏差变号、绝对值至多变为 $3/4$，因此留在该区间且交替趋一。另取 $R=2,c=1$ 的 (7.1)，其正平衡也是一，但当 $x>1$ 时 $1<2x/(1+x)<x$，所以同初值从上方单调下降，从不越界。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** $R=(1/2)/(1/4)=2$，故 $B_*=1,A_*=1/2$。原点的两个对角元为半，非对角元为一和半，最大模特征值 $1/2+\sqrt{1/2}>1$。在正平衡第二行的种子导数换成 $(1/2)/(1+1)^2=1/8$，最大模特征值为 $1/2+\sqrt{1/8}<1$。原点线性化有放大方向，正平衡线性化一致衰减。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 此时 $R=1$，取 $u=(2,1)$，它盖住 $(1,0)$，且 $F(u)=(2,1/2+(1/4)2/(1+2))=(2,2/3)\le u$。保序使从 $u$ 的迭代单调下降；极限是非负平衡，而这里只有零。所以初值 $(1,0)$ 夹在这条轨道和零之间也趋零。原点线性化的最大模特征值是一，单凭它得不到严格衰减；临界结论用到了分母的密度反馈。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** $x_*=(1,1/2)$。下状态 $(1/2,1/4)$ 更新为 $(1/2,\,1/8+1/6)=(1/2,7/24)$，只有第二分量严格上升。上状态 $(2,1)$ 更新为 $(2,\,1/2+1/3)=(2,5/6)$，只有第二分量严格下降。第一式在比例缩放时线性，所以第一轮保持；后续受到改变后的成株分量影响。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** $R=4$，平衡条件给 $B_*=3,A_*=3/2$。但从 $(3,0)$ 起，先到 $(0,2\cdot3/(1+3))=(0,3/2)$，下一步回 $(3,0)$，故得到二周期。留存全零使轴上的点只能轮换到另一条轴，从没有两分量都正，无法把它夹在 $\theta x_*$ 与 $\Theta x_*$ 之间；这不属于定理假设。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 公式 (8.3) 使两个平衡分量各减半，$R$ 的定义不含 $c$，所以阈值不变。新的 $c'B_*'=2c(B_*/2)=cB_*=R-1$，故第二行种子导数依然为 $g/R^2$，其余三项本来就不依赖 $c$；线性化矩阵不变。稀疏增益、平衡规模、平衡附近的微扰响应是三个不同的问题，同样的局部斜率可以出现在不同规模处。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解。** 由于 $c/x_*=d$、$a/y_*=b$，
$$
H=d[x-x_*-x_*\log(x/x_*)]+b[y-y_*-y_*\log(y/y_*)].
$$
链式法则乘去方程里的 $x,y$ 因子，得到
$$
\dot H=d(x-x_*)(a-by)+b(y-y_*)(-c+dx)
=-bd(x-x_*)(y-y_*)+bd(y-y_*)(x-x_*)=0 .
$$

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解。** 植物极值在 $y=y_*$，即对数平面水平轴；正半轴 $u>0$ 上 $\dot v>0$，轨道穿过后 $y$ 由小于 $y_*$ 变为大于它，因此 $\dot x$ 从正变负，对应最大值。$x=x_*$ 的正竖轴 $v>0$ 上 $\dot u<0$，同理食草动物由增转减。在每条半轴上水平集恰有一点，又因角度严格增加，一圈内各出现一次。以植物峰为起点，之后穿过第一象限才到食草动物峰；另一侧半轴分别对应谷值。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解。** 将 $\dot x=ax-bxy$ 在一周期上积分，左边为零，得 $\langle xy\rangle=(a/b)\langle x\rangle=x_*y_*$。因此均匀抽取周期内时刻时两数量的协方差为零。然而联合取值落在一条光滑闭曲线上，且两个边缘取值都有非退化区间。比如取植物接近其最大值时允许的 $y$ 都靠近 $y_*$；再选一个与 $y_*$ 分离但在 $y$ 的取值内部的小区间，则两个事件分别有正时间概率，交却为空。故不独立。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解。** 在 $U=\sqrt c\,u,\ V=\sqrt a\,v$ 中，$\dot U=-\sqrt{ac}\,V+O(V^2)$，$\dot V=\sqrt{ac}\,U+O(U^2)$。令 $R=(U^2+V^2)^{1/2}$，极角速度为 $\sqrt{ac}+O(R)$，误差在角度上一致。$H$ 的唯一零点在原点、次水平集紧，所以 $h\downarrow0$ 时整条水平线上的最大 $R$ 趋零。正对角伸缩保留绕行一圈，周期等于在角度 $0$ 到 $2\pi$ 积分角速度的倒数；由一致收敛得到极限。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解。** 两条坐标轴由向量场不变性及唯一性保持。在 $y=0$ 上，$x(t)=x(0)e^{at}$；在 $x=0$ 上，$y(t)=y(0)e^{-ct}$；原点是平衡。非零轴轨都不是周期，且对数坐标在轴上无定义，故不能把内点闭轨结论延伸到边界。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** $\kappa=1$ 时 $x_*=3/2,\ y_*=1/2$，所以 $p(r)=r^2+(3/2)r+3/2$，判别式 $-15/4$，根为 $(-3\pm i\sqrt{15})/4$。$\kappa=2$ 时 $K=1<x_*$，若形式上代入内点平衡式会得到 $y_*=-1$，已不是正平衡，故不能用它的线性化描述正轨。定理 10.1 给真正的极限 $(1,0)$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 积分 $\frac{d}{dt}\log y=-c+dx$，得
$$
\frac1t\log\frac{y(t)}{y(0)}=-c+\frac d t\int_0^t x(s)\,ds .
$$
定理给 $x(t)\to K$，故右边的时间平均趋向 $-c+dK$。若 $K<x_*$，这是严格负数，说明对数有负的线性首项。若相等，$y(t)\to0$ 但此极限是零；不存在固定 $C,\eta>0$ 使 $y(t)\le Ce^{-\eta t}$ 最终成立，否则对数率的上极限至多 $-\eta$，矛盾。这一步不确定临界的具体幂律。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 正周期轨上非增的 $V$ 或 $W$ 必须恒定。若处于共存区间，由 $\dot V=0$ 得 $x\equiv x_*$，再由 $\dot x=0$ 得 $y\equiv y_*$。否则 $\dot W=0$ 给 $x\equiv K$，再由 $\dot x=-bKy$ 得 $y\equiv0$，与正周期的假设矛盾。局部特征值是否带虚部不影响此论证。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 由 $\kappa x+by=a$、$dx-\tau y=c$ 得
$$
x_\dagger=\frac{a\tau+bc}{\kappa\tau+bd},\qquad
y_\dagger=\frac{da-\kappa c}{\kappa\tau+bd}.
$$
二者按假设为正。取 $V_\dagger=d L(x;x_\dagger)+b L(y;y_\dagger)$，代入相对平衡的两式，交叉项相消，剩下
$$
\dot V_\dagger=-d\kappa(x-x_\dagger)^2-b\tau(y-y_\dagger)^2.
$$
紧次水平集保证全局解；极限聚点的正向轨上 $V_\dagger$ 必恒定，故两平方都为零。唯一聚点即该平衡，所以原轨道收敛。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 把 $H$ 看成第九章解答 9.1 中的原坐标函数，中心固定在 $(c/d,a/b)$。对所有足够小的正 $\kappa$，定理 10.1 使轨道趋于 $(x_*,(a-\kappa x_*)/b)$。之后取 $\kappa\downarrow0$，$H$ 的值因连续性趋零。若先令 $\kappa\downarrow0$，有限时间区间上的参数连续依赖给第九章的闭轨解；它在每个时刻的 $H$ 都等于初值的严格正值。因此再令 $t\to\infty$ 仍为那个正值，两个迭代极限不同。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** $x_*=mh/(ec-m)=2/(3-1)=1$，$K_c=h+2x_*=4$，并且 $u(1)=1$、$u'(1)=2/3$。$K=3$ 时 $y_*=2(1-1/3)=4/3$，迹为 $(2/9)(3-2-2)=-2/9$，行列式为 $(2/3)(4/3)=8/9$，所以局部渐近稳定。$K=5$ 时 $y_*=8/5$，迹 $(2/15)(5-2-2)=2/15$，行列式 $(2/3)(8/5)=16/15$，所以不稳定。植物的平衡量相同，食草动物量及零增长线斜率随 $K$ 改变。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 引理 11.1 给 $x(t)\le B=\max(x(0),K)$。当 $ec=m$，
$$
e u(x(t))-m\le e u(B)-m=-\frac{mh}{h+B}<0.
$$
积分即得 $y(t)\le y(0)\exp[-mh\,t/(h+B)]$。虽然有限 $x$ 处增长率都严格为负，但当 $x\to\infty$ 它趋近零，负数不自动离零一致远；这里用沿这条轨道有效的 $B$ 找到了正衰减率。该率允许依赖初值，并非在任意大初始植物量下都取同一个常数。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 第一特征值一直是 $-r<0$。第二特征值是 $e[u(K)-u(x_*)]$，因 $u$ 严格递增，三种情形的符号依次为负、零、正。前一情况边界平衡局部渐近稳定，后一情况有正特征值而不稳定；正象限中稀少食草动物方向确是可行的扰动方向。中间的等号不满足双曲判别，必须考察非线性行为，不能据零特征值直接说永远保留一部分食草动物。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 参数给 $x_*=1$、$K_c=3$、$y_*=F(1)=2/3$。代入 $u(1)=1$、$u'(1)=1/2$，行列式为 $(1)(1/2)(2/3)=1/3$，迹为零。特征值为 $\pm i/\sqrt3$，线性振荡的周期为 $2\pi\sqrt3$。这个数只来自线性矩阵的角频率；非线性系统是否有接近的实际周期轨道、它是否稳定以及实际周期如何，都不能仅由这对特征值推出。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** $u(x)=\gamma h x/(h+x)$，故对 $0\le x\le B$，有 $|\gamma x-u(x)|=\gamma x^2/(h+x)\le\gamma B^2/h$，趋于零一致。足够大 $h$ 时 $ec=e\gamma h>m$，于是
$$
x_*=\frac{mh}{e\gamma h-m}\longrightarrow\frac{m}{e\gamma},\qquad
K_c=h+2x_*\sim h.
$$
若固定 $K$ 下仍存在内点平衡，则足够大 $h$ 必有 $K<K_c$，局部迹为负。如果在此过程中根本不再共存，则也没有同一内点失稳可言。这个极限只比较有界植物水平，不把 $K$ 和 $h$ 一同放到无穷。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** $x_*=1$，$u(1)=1$，且
$$
y_*=F(1)=1/2,\qquad
u(x)-u(1)=\frac{x-1}{1+x},\qquad
F(x)-F(1)=-\frac{x(x-1)}4 .
$$
故 $\dot V=-x(x-1)^2/[4(1+x)]$，在正象限除 $x=1$ 外严格负。此处 $K=h+x_*=2$，因等号时 (12.2) 的最后因子还等于 $-x<0$，没有失去正内部的严格性；再用恒定 $x$ 必需 $y=1/2$，得端点 2 也在全局窗口内。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** $0\le L(y;y_*)\le V_0$，而 $L(y;y_*)\ge-y_*-y_*\log(y/y_*)$（舍去非负项 $y$）。因此 $\log(y/y_*)\ge-1-V_0/y_*$，指数化即得。植物项满足 $L(x;x_*)\le V_0(h+x_*)/(eh)$，同理有
$$
x(t)\ge x_*\exp\left[-1-\frac{V_0(h+x_*)}{eh\,x_*}\right].
$$
这些是依赖初值的下界，因为 $V_0$ 随初值改变。若允许一开始就任意接近坐标轴，就没有对包含 $t=0$ 的所有轨道都适用的统一正下界。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** $u(K)=u(1)=1$，故边界第二特征值 $eu(K)-m=0$。$F(x)=(1+x)(1-x)/2$、$u(x)-u(1)=(x-1)/(1+x)$。代 (12.3) 得 $\dot W=-(x-1)^2/2$。固定下降量的紧集上，任一渐近聚点启动后只能保持 $x=1$；若该聚点还有 $y>0$，该处 $\dot x=-y<0$，与保持 $x=1$ 矛盾。因此唯一聚点是 $(1,0)$，$y$ 的确趋于零；没有用零特征值推出速率。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 仍有 $x_*=1$、$K_c=3$，所以 $K=5/2$ 对应负迹，且 $\det J_*>0$，得到局部渐近稳定。取 $x=1/4$，则 $K-h-x-x_*=1/4>0$，而 $x-x_*=-3/4$；由 (12.2) 得 $F(x)-F(x_*)=-3/80$，$u(x)-u(x_*)=-3/5$，故 $\dot V=9/400>0$，与当下 $y$ 无关。某一个候选下降量失去单调性，只说明该证明不覆盖这个参数，不是否定实际轨道可能全局收敛的反例。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 散度随 $F'(x)$ 的符号变化；此处 $K-h=x_*/2$，转折在 $x=(K-h)/2=x_*/4$。植物量较小的一侧 $0<x<x_*/4$ 为正，另一侧 $x>x_*/4$ 为负，故命题 12.3 的严格同号证据不可用。另一方面 $x_*<h$ 使 $K=h+x_*/2>x_*$，且 $K<h+x_*$，定理 12.1 完全适用，证得全局收敛。两者用的是导数 $F'$ 与基准点的差 $F(x)-F(x_*)$ 两种不同信息，自然不必同一范围成立。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1** 此处 $\ell(a)=e^{-a}$。龄期 $1/2$ 小于时间 $1$，倒推遇到的是时刻 $1/2$ 的出生边界，所以 $n(1,1/2)=e^{-1/2}B(1/2)=(5/2)e^{-1/2}$。龄期 $2$ 大于时间 $1$，倒推到时刻零、龄期 $1$ 的初始植株，故 $n(1,2)=(e^{-2}/e^{-1})n_0(1)=e^{-2}$。题目只给了输运两处的数据；不要求给定的 $B$ 自己满足繁殖边界。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2** 在 $t<a_0$ 时，所有卷积项 $K^{*j}*F$（$j\ge1$）需要至少 $ja_0$ 的等待，尚未出现，故 $B(t)=F(t)$。在 $a_0\le t<2a_0$，可能非零的项只有 $j=0,1$；正是 $F+K*F$。$F$ 来自原有植株，卷积项来自它们先产生的新生植株再等到自己的繁殖龄，后续再一层更新来不及出现。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3** 新存活因子为 $\ell_c(a)=e^{-ca}\ell(a)$，所以新核 $K_c(a)=e^{-ca}K(a)$。若新根为 $r_c$，则 $\int e^{-r_c a}K_c(a)\,da=\int e^{-(r_c+c)a}K(a)\,da=1$。旧根唯一，所以 $r_c+c=r$，即 $r_c=r-c$。这是精确等式，而不是只在 $c$ 很小时成立的线性近似。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4** 若 $r>0$，在 $a\in[a_0,A]$ 有 $e^{-rA}\le e^{-ra}\le e^{-ra_0}$，故 $R_0e^{-rA}\le1\le R_0e^{-ra_0}$，即 $\log R_0/A\le r\le\log R_0/a_0$。若 $r<0$，指数随 $a$ 增大，反得 $R_0e^{-ra_0}\le1\le R_0e^{-rA}$，即 $\log R_0/a_0\le r\le \log R_0/A$。给定 $R_0=2,a_0=1,A=3$，得到 $\log2/3\le r\le\log2$，在核于一个正长度区间上为正的假设下两端实际上都严格。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5** 初值的每个非零龄期 $s$ 都超过 $A_{\rm f}$，往后一切龄期 $s+t$ 更大，故 $b(s+t)n_0(s)=0$。于是 $F=0$，由出生更新解的唯一性 $B=0$，并非有一个正根就一定有新生。到 $t>A$ 时所有允许龄期都来源于边界，特征线公式给 $n(t,a)=\ell(a)B(t-a)=0$；初始队列已全部越过允许龄期上限。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1** $R_0=1$ 给 $r=0$，而 $\ell(a)=e^{-\mu_0 a}$，所以 $p_\infty(a)=\mu_0 e^{-\mu_0 a}/(1-e^{-\mu_0 A})$，$0\le a\le A$。分部积分得
$$
\frac{\int_0^A a e^{-\mu_0 a}\,da}{\int_0^A e^{-\mu_0 a}\,da}
=\frac1{\mu_0}-\frac{A}{e^{\mu_0 A}-1}.
$$
当 $\mu_0\downarrow0$，$e^{-\mu_0 a}$ 在 $[0,A]$ 上一致趋于一，因此密度趋于 $1/A$，平均龄期自然趋于 $A/2$，不用直接相减两个发散项。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2** 两个初始根都为零，所以初始倾斜核就是原概率核。两平均龄期分别为 $2$、$3$，故按命题 14.2，两个导数分别为 $1/2$、$1/3$。乘同一个 $e^\theta$ 对总贡献造成同样的变化；导数不同完全来自贡献时间被推迟，而不是先给后者一个较小的总贡献。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3** 令 $w=\log2>0$。原核给 $-w\le r\le-w/2$，平移后的核给 $-w/2\le\widetilde r\le-w/3$，都用第 13 章针对 $R_0<1$ 的界。严格性不必比较这些界的端点是否共享：新核在旧根处的 Laplace 积分等于 $e^{-r}$，因 $r<0$ 而大于一，且新函数严格下降，所以 $r<\widetilde r<0$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4** 取 $B(t)=e^{rt}(2+\sin(2\pi t/\tau))$，在初始区间与后续时间都按此式定义。周期部分在 $t-\tau$ 不变，且 $R_0 e^{-r\tau}=1$，故满足纯延迟方程。$B(t)>0$，除以 $e^{rt}$ 后仍有非恒定的周期波动。其等待律集中在 $\{\tau\}$，是格距 $\tau$ 的格点分布，并非定理所用的非格点连续核，因此并不反驳稳定极限。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5** 两个均匀变量的均值为零，故 $K_h/R_0$ 的平均龄期总为 $2$。对 $s\ne0$，一个均匀变量的指数平均可写成 $\int_0^1\cosh(shx/2)\,dx$，它随 $h>0$ 严格增加。因两个均匀变量独立，$\int e^{-sa}K_h(a)\,da=R_0e^{-2s}(\int_0^1\cosh(shx/2)\,dx)^2$，所以对固定非零 $s$ 也严格随 $h$ 增加。若 $R_0\ne1$，两实根均非零；将较小 $h$ 的根代进较大 $h$ 的函数会得到大于一，而函数对 $s$ 下降，故较大 $h$ 的根严格较大。若 $R_0=1$，根都为零。原始平均龄期相同并不意味着整条贡献时间分布相同。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1 解。** 代入速率公式，有
$$
 \begin{array}{c|rrrrrr}
 k&0&1&2&3&4&5\\\hline
 \lambda_k&0&12/5&18/5&18/5&12/5&0\\
 \mu_k&0&2&4&6&8&10
 \end{array}
$$
零状态两方向速率皆为零，因此吸收；五状态的上跳速率为零，不会越过斑块总数。对所有非零状态，$\mu_k=2k\ge2$，且 $\lambda_k\ge0$，总跳跃率确实至少为二。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2 解。** 只有状态零和一。$\lambda_0=\lambda_1=0$，后者是因为状态一已经占满全部斑块。$\mu_1=e$，所以从状态一到零仅需要一次速率为 $e$ 的指数等待，其均值为 $1/e$。故 $t_1=1/e$，与 $c$ 无关；(15.3) 也直接给 $d_1=t_1=1/\mu_1$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3 解。** $c=0$ 时所有上跳速率皆为零，故 (15.3) 给 $d_k=1/(ek)$。从而
$$
 t_1=\frac1e,\qquad t_2=\frac{3}{2e},\qquad t_3=\frac{11}{6e}.
$$
独立地，从状态三出发，必依次经历三、二、一三个非零状态；相应平均等待分别为 $1/(3e),1/(2e),1/e$，它们相加恰为 $11/(6e)$。另外两个初始态是同一求和的截断，故结果一致。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4 解。** 速率为 $\lambda_1=2,\lambda_2=2,\lambda_3=0$，及 $\mu_1=1,\mu_2=2,\mu_3=3$。从最高状态开始，递推得
$$
 d_3=\frac13,\qquad d_2=\frac12+\frac13=\frac56,\qquad
 d_1=1+2\cdot\frac56=\frac83.
$$
由于 $t_0=0$，把差分逐项累加，
$$
 t_1=\frac83,\qquad t_2=\frac72,\qquad t_3=\frac{23}6 .
$$
可在原方程直接核对：$\mu_1d_1-\lambda_1d_2=8/3-10/6=1$、$\mu_2d_2-\lambda_2d_3=10/6-2/3=1$、$\mu_3d_3=1$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5 解。** $p_*=1/(1+2)=1/3$，定理 15.1 给所有初始状态的统一上界为 $2/(1\cdot(1/3)^2)=18$。而按 (15.3)，$d_2=1/2$、$d_1=3/2$，所以 $t_1=3/2,t_2=2$，最大实际平均时间仅为二。上界的推导把所有连续下降路径的概率统一以最不利下界 $p_*^N$ 估计，也把每次正状态等待的均值统一以 $1/e$ 代替；这两项都会损失精度。因此十八保证了吸收期望有限，却不等于实际时间，和精确递推无矛盾。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1 解。** 在 $c=0$ 时，方差项的系数恰为零，(16.2) 化为 $\dot m_N=-em_N$。以初值 $m_N(0)=x_N$ 求得
$$
 m_N(t)=x_N\exp(-et).
$$
确定方程 (16.3) 也变成 $\dot x=-ex$，同初值下有完全相同的解。这是漂移为线性时的特殊现象，而非一般随机模型的均值都符合确定方程。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2 解。** 两份分布的均值都是 $1/2$，第一份方差为零，第二份方差为 $1/4$。代入 (16.2)，两种均值导数依次为
$$
 \dot m_A(0)=\frac c4-\frac e2,\qquad
 \dot m_B(0)=-\frac e2 .
$$
相差 $c/4$；若 $c>0$，二者初始增长率不同。两份分布虽有相同均值，第二份中的样本总在空或满的端点，上跳速率在两端皆为零；第一份处于中间比例仍可上跳。由此也可直接理解方差项所造成的差异。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3 解。** $L=c+e=2$，初值误差为零。取 $T=1/2$，(16.6) 给
$$
 \mathbb E\sup_{0\le t\le1/2}|X_N(t)-x(t)|^2\le\frac{8\exp(2)}N.
$$
由 Markov 不等式，
$$
 \mathbb P\left(\sup_{0\le t\le1/2}|X_N(t)-x(t)|>1/10\right)
 \le\frac{800\exp(2)}N.
$$
要求这项不超过 $1/20$，取偶数 $N\ge16000\exp(2)$ 即可。由于 $\exp(1)<3$，简单的更强充分条件是偶数 $N\ge144000$。这里只是在验证一个保守的理论界，不表示真实概率在更小规模不能满足该容差。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4 解。** $c=e>0$ 时，方程为 $\dot x=-cx^2$。若 $x_0=0$，解恒为零；若 $x_0>0$，分离变量得 $1/x(t)=1/x_0+ct$，故可统一写为
$$
 x(t)=\frac{x_0}{1+cx_0t}.
$$
该解趋于零。每个有限占据链的长时间均值也趋于零；对固定时间，由定理 16.3 仍能得到均值的确定性极限。因此先让 $N\to\infty$ 或先让 $t\to\infty$，这两个迭代极限都为零。此处两个极限相同，并不否定 $c>e$ 时的不同结果。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5 解。** 取整保证 $|x_N-x_0|\le1/N$，所以 (16.6) 右端至多
$$
 2\exp(2LT)(N^{-2}+4LT/N)
$$
（这里 $L=c+e$）。对固定 $T$，这是 $O(N^{-1})$。在 $T_N=(\log N)/(4L)$ 时，$\exp(2LT_N)=\sqrt N$ 且 $4LT_N=\log N$，所以该上界为
$$
 2N^{-3/2}+\frac{2\log N}{\sqrt N}\longrightarrow0 .
$$
因此在这个缓慢增长的时间窗内仍可获得一致均方逼近。不过该结论只覆盖给定的 $T_N$ 序列，不允许把任意增长速度或无限时域代入同一估计。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

对该边，$L(1,2)=(-1,1)$。代入方程，第一分量为 $0-1+1=0$，第二分量为 $5-4-1=0$。两分量都正，故存在正平衡已保证 $\Lambda>0$；也可验算 $A=\begin{pmatrix}-1&1\\1&3/2\end{pmatrix}$ 的行列式为 $-5/2<0$，两实特征值一正一负。初态 $(0,1)$ 非零非负，所以任意正时间后两个分量都正，并由定理 17.3 趋于唯一正平衡 $(1,2)$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

因为 $A=rI-DL$，半正定的 $L$ 具有零特征值，全一向量属于核，故最大特征值恰 $r>0$。向量 $(r/c)\mathbf1$ 满足 $L\mathbf1=0$，且每个局部增长项 $r(r/c)-c(r/c)^2=0$，因此是正平衡。由定理 17.3 的唯一性，它就是全体非零非负初态的极限，且此表达不含 $D$。耦合可以影响收敛过程而不影响这个均一平衡。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

设 $r_{\max}=\max_i r_i<0$。对任意单位向量 $v$，$v^\mathsf TAv=\sum_i r_iv_i^2-Dv^\mathsf TLv\le r_{\max}<0$，故 $\Lambda<0$。设总密度 $S(t)=\sum_i x_i(t)$，交换项和为零，二次项非正，且各密度非负，故 $\dot S\le r_{\max}S$。乘以 $e^{-r_{\max}t}$ 积分得 $S(t)\le e^{r_{\max}t}S(0)$，每个密度也被这一下降量控制。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

有 $A=\begin{pmatrix}-1&2\\2&-4\end{pmatrix}$，迹为负五、行列式零，所以特征值是零与负五。最高特征向量可取 $(2,1)$，因第一行 $-2+2=0$、第二行 $4-4=0$。于是 $\Lambda=0$，定理 17.3 的临界情况告诉我们没有正平衡，所有非负初态都趋于零，即使线性化有一个不衰减方向，二次抑制仍使该结论成立。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

取两顶点间无边，令 $r_1=1,r_2=-1,c_1=c_2=1,D=1$。此时 $A=\operatorname{diag}(1,-1)$，最高特征值为一。若初态 $(0,1)$，第一分量始终为零，第二分量满足 $\dot x_2=-x_2-x_2^2$，由比较或指数上界可知趋于零。连通性去掉后，严格正性及引理 17.2 的严格正最高特征向量都不再保证；不能从这种边界初态选择一个严格正的常数下解来夹住它。因此全局吸引结论不能仅从最高特征值为正推出。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

二阶矩阵为 $\begin{pmatrix}1-D&D\\D&-2-D\end{pmatrix}$，故最高特征值是
$$
 \Lambda(D)=\frac{-1-2D+\sqrt{9+4D^2}}2 .
$$
零点条件为 $\sqrt{9+4D^2}=1+2D$，两侧均非负，平方得到 $8=4D$，即 $D=2$。由严格递减性知小于二时为正，大于二时为负。最后 $\sqrt{9+4D^2}-2D=9/(\sqrt{9+4D^2}+2D)\to0$，故最高特征值趋于 $-1/2=\bar r$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

矩阵为 $\begin{pmatrix}1-D&D\\D&-1-D\end{pmatrix}$，最高特征值 $-D+\sqrt{D^2+1}>0$ 对每个有限正 $D$ 成立，所以由定理 17.3 有唯一正平衡。此例 $\bar r=(1-1)/2=0$，由定理 18.3，正平衡在 $D\to\infty$ 时趋于零。前一陈述针对每个固定有限参数的严格正性，后一陈述针对跨参数极限的值；一列严格正向量可以有零极限，两者没有矛盾。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

此时 $\bar r=1,\bar c=2$，故极限为 $(1/2,1/2)$。最大坐标估计可取 $M=\max(3/1,-1/3,0)=3$。局部项的统一范数界可取
$$
 B=\sqrt{(3\cdot3+1\cdot9)^2+(1\cdot3+3\cdot9)^2}
   =\sqrt{18^2+30^2}=6\sqrt{34}.
$$
拉普拉斯矩阵为 $\begin{pmatrix}2&-2\\-2&2\end{pmatrix}$，最小正特征值四。因此 $\|x^{(D)}-\bar x_D\mathbf1\|\le3\sqrt{34}/(2D)$。此界并不需要计算有限 $D$ 的具体平衡根。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

局部量 $K_1=1,K_2=1/2$，不相等。故 (18.4) 给 $4/(1+2)<S_D<1+1/2$，亦即 $4/3<S_D<3/2$。强耦合下总量趋于 $4/3$，相应密度向量趋于 $(2/3,2/3)$。独立平衡向量 $(1,1/2)$ 上局部增长项分别为零，但设连接边权为 $w>0$，则 $L(1,1/2)=(w/2,-w/2)\ne0$，所以 $D>0$ 时交换项不能消失，向量不是耦合平衡。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

Cauchy–Schwarz 给 $(\sum_iK_i)(\sum_iK_i^{-1})\ge m^2$，等号当且仅当各正数 $K_i$ 相等，因为相等要求向量 $(\sqrt{K_i})_i$ 与 $(1/\sqrt{K_i})_i$ 成比例。故 (18.4) 的两个边界值相同恰在此情形。若共同值为 $K>0$，则平衡方程在 $K\mathbf1$ 处各局部项及交换项全为零。由定理 17.3 唯一性，$x^{(D)}=K\mathbf1$、$S_D=mK$ 对所有 $D>0$ 成立。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1 解。** 给定计数为一，下一代服从 $\operatorname{Binomial}(4,1/4)$。用二项式系数计算，
$$
 (P_{10},P_{11},P_{12},P_{13},P_{14})
 =\frac1{256}(81,108,54,12,1).
$$
五项分子之和为256，均值为
$$
 (108+2\cdot54+3\cdot12+4\cdot1)/256=1.
$$
平均计数保持一，但这并不表示下一代计数必为一。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2 解。** 初始比例 $p_0=1/2$，初始 $h(p_0)=1/4$。鞅均值给两代后的期望比例仍为一半。异质度衰减因子为 $(1-1/4)^2=9/16$，故
$$
 \mathbb E h(P_2)=9/64,\qquad
 \operatorname{Var}(P_2)=1/4-9/64=7/64.
$$
如果使用两个有放回独立抽取标记不同的概率而非指标 $h$，其期望为 $2\mathbb E h(P_2)=9/32$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3 解。** 从唯一内部状态一开始，每一步留在一的概率为 $1/2$，吸收到零或二的总概率也为 $1/2$。所以对 $n\ge1$，
$$
 \mathbb P(\tau=n)=(1/2)^{n-1}(1/2)=2^{-n}.
$$
由尾和计算 $\mathbb E\tau=\sum_{n=0}^\infty2^{-n}=2$。每次从内部逃向二的单步概率为 $1/4$，故最终到达二的概率为 $\sum_{n=1}^\infty(1/2)^{n-1}/4=1/2$，正好等于初始比例。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4 解。** $p_0=1/2$、$C=10^2(1/4)/(10-1)=25/9$、$q=9/10$，故
$$
 \mathbb P(\tau>20)\le \frac{25}{9}(9/10)^{20}\approx0.338.
$$
由 $n_0=\lceil\log(25/9)/[-\log(9/10)]\rceil=10$，定理给 $\mathbb E\tau\le10+10=20$ 代。注意这只是上界，不是该十位置链平均吸收时间的精确值。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5 解。** 对每个固定有限 $N$，$0<q_N=1-1/N<1$，故
$$
 \lim_{n\to\infty}\mathbb E h(P_n)
 =\lim_{n\to\infty}q_N^n h(i_N/N)=0.
$$
因此先取长时间极限再取群体大小极限，结果为零。反过来对固定 $n$，$q_N^n\to1$ 且 $h(i_N/N)\to h(p)$，所以
$$
 \lim_{n\to\infty}\lim_{N\to\infty}\mathbb E h(P_n)=p(1-p)>0.
$$
两个极限不交换。在无限群体的固定代数尺度内抽样噪声消失，有限群体在无限代数内却终将丢失一个标记。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 当前比例 $p=1/3$，$q_i=i(N-i)/N^2=2/9$。因此下一计数零、一、二的概率依次为 $2/9,5/9,2/9$。比例增量为 $-1/3,0,1/3$，均值为零，条件方差为
$$
 (2/9)(1/3)^2+(2/9)(1/3)^2=4/81.
$$
当前 $h(p)=2/9$，故下一步期望指标为 $2/9-4/81=14/81$，相对当前的衰减因子为 $7/9=1-2/3^2$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** $H_1=1,H_2=3/2,H_3=11/6$，调和公式给
$$
 T_1=3(3\cdot11/6-1-2\cdot3/2)=9/2 .
$$
独立地，由 $q_1=q_2=2/9$、$T_0=T_3=0$，期望递推给
$$
 \frac49T_1-\frac29T_2=1,\qquad
 \frac49T_2-\frac29T_1=1.
$$
相减得 $T_1=T_2$，代入得 $(2/9)T_1=1$，所以 $T_1=T_2=9/2$。两方法一致，平均吸收时间单位是单次选择及替换步数，不是同步重采样的代数。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** 中性固定概率等于初始比例，故起始计数一与二的固定到 A 概率分别为 $1/4,1/2$。吸收时间由 (20.3) 为
$$
 T_1=4(4\cdot25/12-1-3\cdot11/6)=22/3,\qquad
 T_2=4(4\cdot25/12-2\cdot3/2-2\cdot3/2)=28/3.
$$
这个模型中内部二阶差分 $T_{i+1}-2T_i+T_{i-1}=-1/q_i<0$，且关于计数对半的点对称，所以 $T_i$ 向中点递增、过中点递减（奇数群体时两中央位置等高）。起始计数二比一更接近中点，期望吸收步数相应更大，正与所算数值相符。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 对固定 $t\ge0$，由于 $\log(1-z)/z\to-1$，
$$
 \lfloor Nt\rfloor\log(1-1/N)
 =\frac{\lfloor Nt\rfloor}N\frac{\log(1-1/N)}{1/N}\longrightarrow-t.
$$
同理
$$
 \left\lfloor\frac{N^2t}2\right\rfloor\log(1-2/N^2)
 =\frac{2\lfloor N^2t/2\rfloor}{N^2}\frac{\log(1-2/N^2)}{2/N^2}\longrightarrow-t.
$$
指数化后两个衰减因子均趋于 $e^{-t}$。若初始比例趋于 $1/4$，则 $h(p_N)\to3/16$，所以两个期望指标的极限均为 $3e^{-t}/16$。比较的是同一初始比例下按不同步数换算的二阶量，不能仅由此断定路径收敛。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 对偶数 $N$、$i=N/2$，式 (20.3) 化为
$$
 \frac{T_{N/2}}{N^2}=H_N-H_{N/2}\longrightarrow\log 2.
$$
对初始单标记，则由 (20.5)
$$
 \frac{T_1}{N\log N}=\frac{H_{N-1}}{\log N}\longrightarrow1,
$$
因为 $\log N\le H_{N-1}\le1+\log(N-1)$。第一种初始比例固定为一半，平均吸收步数为 $N^2$ 量级；第二种初始比例为 $1/N\to0$，平均步数是较小的 $N\log N$ 量级。不能把第一种内部初态的极限直接代入一个随 $N$ 趋于边界的初始比例。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 总投入数 $4^3=64$。三个来源不同有 $4\cdot3\cdot2=24$ 种，恰有两个不同则先选被并在一起的一对（三种），再为两个组指定不同来源（十二种），共三十六种；只有一个来源时有四种。归一化得 $24/64=3/8$、$36/64=9/16$、$4/64=1/16$，其和为 $64/64=1$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 四块分成两对的方式数为三（固定第一块，它可选其余三块之一，剩下两块唯一配对）；三块加一块的方式数为四（指定留单块的一个）。每个这样的二块目标转移为 $(N)_2/N^4$，故所求两概率分别为 $3(N-1)/N^3$ 和 $4(N-1)/N^3$。全部合成一块的概率为 $N/N^4=1/N^3$。乘 $N$ 分别为 $3(N-1)/N^2$、$4(N-1)/N^2$、$1/N^2$，均趋零；这里没有把三合并和同时双对合并误计为截然不同的时间步。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 两个独立来源相同的概率为 $N/N^2=1/N$，未合并时仍为不同两位置，下一代规则独立相同。于是 $\Pr(W>m)=(1-1/N)^m$，尾和给 $\mathbb EW=N$。尺度变为 $W/N$ 后，$\Pr(W/N>t)=(1-1/N)^{\lfloor Nt\rfloor}\to e^{-t}$，即参数一的指数分布。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** $T_{2,4}=4$，因此 $T_{3,4}=(1+(9/16)\cdot4)/(1-3/8)=26/5$ 代。若简单采用每代三对中的合并概率近似 $3/4$，等候几何均值为 $4/3$，再加总会经历的两块等待四代，得 $16/3$ 代。两数不同：实际三块首次离开的概率是 $5/8$ 而非 $3/4$，且离开时可能三块直接并成一块，根本不会经过两块阶段。两项修改的影响方向不同，精确递推把二者都计算进去。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 固定 $k$，令 $L_{k,N}=T_{k,N}/N$。由 (21.5)，
$$
 L_{k,N}=\frac{1}{N q_{k,N}}
       +\sum_{j<k}\frac{p_{kj}^{(N)}}{q_{k,N}}L_{j,N},
 \qquad q_{k,N}=1-p_{kk}^{(N)}.
$$
已知 $L_{1,N}=0$；若对所有小于 $k$ 的指标已经得到有限极限，则这些量一致有界。$N q_{k,N}\to\binom{k}{2}$，离开的目标块数为 $k-1$ 的条件概率趋于一，其余趋零，故 $L_{k,N}\to 1/\binom{k}{2}+L_{k-1}$，归纳得 $L_n=\sum_{k=2}^n2/(k(k-1))=2(1-1/n)$，包含 $n=1$ 的空和。这个论证处理了期望收敛，不必从弱收敛直接推出它。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 三、两块等待的参数为三和一，独立。$H_3=\tau_3+\tau_2$ 故均值 $1/3+1=4/3$、方差 $1/9+1=10/9$；$L_3=3\tau_3+2\tau_2$，均值 $1+2=3$、方差 $9/9+4=5$。协方差由独立性为 $3\operatorname{Var}(\tau_3)+2\operatorname{Var}(\tau_2)=1/3+2=7/3$。它不为零，两统计量共享同一批等待时间。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 六种组成均等概率，分别是 $(3,1,1),(1,3,1),(1,1,3),(2,2,1),(2,1,2),(1,2,2)$。第一位置恰为二的两种，概率 $2/6=1/3$；其他指定位置同理。这是指定块的大小为二，而非全图仅有一个大小二的块（后者在这些组成中不能发生）。块数期望为 $3/3=1$：后三种各有两个大小二的块，前三种没有，直接求均值也为一。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 首次合并必从四个单叶产生大小型 $2+1+1$。再次在三个块的三对中选一对，若选两个单叶相并（一个可能对），得到 $2+2$；若选大小二块与一个单叶合并（两个可能对），得到 $3+1$。所以两概率分别为 $2/3,1/3$，按题目顺序即 $1+3$ 为 $2/3$，$2+2$ 为 $1/3$。两块阶段大小二块数期望是 $2(1/3)=2/3$，独立等待的参数一，期望为一，故该阶段大小二长度期望为 $2/3$。在三块阶段已有一个大小二块，平均停留 $1/3$，二者相加也给总体期望一。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 五块阶段都是单叶，无贡献。四块阶段必有一个大小二块，等待均值 $1/6$，贡献 $1/6$。三块阶段由 (22.3) 或第二题得到大小二块数期望一，等待均值 $1/3$，贡献 $1/3$。两块阶段四种组成 $(1,4),(2,3),(3,2),(4,1)$ 均匀，大小二块数期望 $1/2$，等待均值一，贡献 $1/2$。合计 $1/6+1/3+1/2=1$，恰等于 (22.4) 对 $j=2$ 的预测。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 积分比较给 $\log n\le h_{n-1}\le1+\log(n-1)\le1+\log n$，因此 $\mathbb EL_n$ 与 $2\log n$ 相差在零与二之间。又 $\operatorname{Var}(L_n)\le8$，因为 $1+\int_1^\infty x^{-2}dx=2$。若 $2\epsilon\log n>2$，事件 $|L_n/(2\log n)-1|>\epsilon$ 迫使 $|L_n-\mathbb EL_n|>2\epsilon\log n-2$，由 Chebyshev 得概率上界 $\min(1,8/(2\epsilon\log n-2)^2)$；若分母中的差非正，使用平凡上界一。对任意固定 $\epsilon>0$，前一情形最终成立且上界趋零，所以是依概率收敛。并没有从这一估计断言所有不同样本大小的树都已构造在同一概率空间或者几乎处处收敛。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 六对各速率一，四个终止各速率 $\theta/2=1$，总速率十。指定一块终止概率 $1/10$，指定一对合并概率也是 $1/10$。四个终止与六个合并事件的总概率分别为 $2/5,3/5$，相加为一。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** $(1)^{\overline4}=24$。指定的 $3+1$ 分块权重为 $2!/24=1/12$，指定 $2+2$ 分块权重为 $1!1!/24=1/24$。前者的单元素标签可四选一，合计 $1/3$；后者分成无序两对有 $\binom42/2=3$ 种，合计 $1/8$。两类同为两个块，却拥有不同的单份及总概率。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 单块分块概率为 $\theta(n-1)!/(\theta)^{\overline n}$，全单元素分块则为 $\theta^n/(\theta)^{\overline n}$。若 $\theta=1$，分母为 $n!$，所以前者为 $1/n$，后者为 $1/n!$。当 $n=1$ 时二者为同一事件，概率均为一。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 选五个标签中一个作为单元素块，再把剩下四个分成无序两对，有 $5\cdot3=15$ 份分块。也可由 $5!/[(2!)^2\,2!]=15$ 得到。每份含三个块、内部阶乘都为一，概率 $2^3/(2\cdot3\cdot4\cdot5\cdot6)=1/90$，总概率 $15/90=1/6$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 分母为 $\theta+5=8$。新样本独自成块时大小型 $3+2+1$，概率 $3/8$；加入较大块时大小型 $4+2$，概率 $3/8$；加入较小块时 $3+3$，概率 $2/8=1/4$。这些概率和为一。由定理23.2，它们是目标分块概率与旧分块概率的比，完全由当前块大小确定，因而不需要另外保留过去合并事件的次序。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 生成函数为

$$
\frac{z(z+1)(z+2)(z+3)}{24}
=\frac{6z+11z^2+6z^3+z^4}{24}.
$$

故 $K_4=1,2,3,4$ 的概率分别为 $6/24,11/24,6/24,1/24$。由独立 Bernoulli，均值为 $1+1/2+1/3+1/4=25/12$，方差为 $0+1/4+2/9+3/16=95/144$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 对 $j=1$，阶乘比为 $4/(2+4-1)=4/5$，所以 $\mathbb E C_1=8/5$。对 $j=2$，阶乘比为 $(4\cdot3)/(4\cdot5)=3/5$，所以 $\mathbb E C_2=3/5$。它们分别小于对应的极限均值二和一，有限样本不能直接以极限值代替。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** $\theta=1$ 时只要选定标签总数不超过五，阶乘比就是一。故 $\mathbb E C_1 C_2=1/2$，$\mathbb E C_2^{\underline2}=1/4$。均值分别为一、$1/2$，所以

$$
\operatorname{Cov}(C_1,C_2)=1/2-1\cdot1/2=0,\qquad
\operatorname{Var}(C_2)=1/4+1/2-(1/2)^2=1/2.
$$

零协方差不表示有限样本联合独立。例如 $C_2\ge2$ 时至少用掉四个标签，就不能再有两个单元素块。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 由定理24.4 的整数概率收敛，前两项分别趋于独立均值 $\theta,\theta/2$ 的 Poisson 变量，故概率极限为

$$
e^{-\theta}\left(\frac\theta2e^{-\theta/2}\right)
=\frac\theta2 e^{-3\theta/2}.
$$

这只取固定的 $J=2$。对所有不断变化到 $n$ 的块数，确定的恒等式 $\sum_{j=1}^n j C_j=n$ 仍成立，不能是一族独立且各自非退化的 Poisson 变量。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 由定理24.1，$\mu_n=3\log n+O(1)$、$\sigma_n^2=3\log n+O(1)$。所以

$$
Z_n=\frac{\sigma_n}{\sqrt{3\log n}}\frac{K_n-\mu_n}{\sigma_n}
+\frac{\mu_n-3\log n}{\sqrt{3\log n}}.
$$

前面乘子趋于一，最后加数趋于零。引用概率论的 Slutsky 引理（确定系数趋于常数时保留相应的弱收敛），结合定理24.2 得 $Z_n\Rightarrow N(0,1)$。精确矩标准化在有限样本时严格有零均值与单位方差；用对数主项标准化这两者只在极限上成立。

</div>
