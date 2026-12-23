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
