# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 按式（1.1），第一列和第二列的差分分别为

$$
\begin{aligned}
(\Delta_G u^0)(1,1)&=(6-0)+(3-0)=9,\\
(\Delta_G u^0)(2,1)&=(0-3)+(9-3)=3,\\
(\Delta_G u^0)(1,2)&=(0-6)+(0-6)+(9-6)=-9,\\
(\Delta_G u^0)(2,2)&=(3-9)+(3-9)+(6-9)=-15.
\end{aligned}
$$

左右翻转既不改变初图，也不改变邻接关系，所以第三列的差分与第一列相同。由式（1.2），

$$
\Delta_G u^0=\begin{pmatrix}9&-9&9\\3&-15&3\end{pmatrix},
\qquad
u^1=u^0+\tfrac13\Delta_G u^0=\begin{pmatrix}3&3&3\\4&4&4\end{pmatrix}.
$$

只有第二列的两个像素各有三个邻点，它们的中心系数是 $1-\tfrac13\cdot3=0$。其余四个像素各有两个邻点，中心系数是 $1/3$。旧图总和为 $6+(3+9+3)=21$，新图总和为 $3\cdot3+3\cdot4=21$，与命题 1.4 一致。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 按定义 1.1，沿第一个坐标方向的邻点数只取决于行号。若 $m=1$，没有这类邻点；若 $m=2$，每个行号都能向另一行走一步，恰有一个邻点；若 $m\ge3$，内部行号向两个方向都能走一步，而任何行号都不可能有两个以上这样的邻点。所以沿第一个坐标方向的最大邻点数是 $\min(2,m-1)$。对列号使用同样的三种情形，沿第二个坐标方向的最大邻点数是 $\min(2,n-1)$。

两种方向的邻点互不重叠，因此任一像素的邻点数不超过这两个最大值之和。又因为网格是行号集合与列号集合的直积，可以独立选取分别达到最大值的行号和列号，两者组成的像素达到这个和。所以 $D=\min(2,m-1)+\min(2,n-1)$。

由命题 1.5，$\tau D\le1$ 足以保证任意初图在所有步都不越界。当 $D>0$ 时，命题 1.6 排除了任何更大的步长。各尺寸的结果为：

- $1\times1$：$D=0$，允许所有 $\tau\ge0$；
- $1\times2$：$D=1$，允许 $0\le\tau\le1$；
- $2\times5$：$D=3$，允许 $0\le\tau\le1/3$；
- $4\times5$：$D=4$，允许 $0\le\tau\le1/4$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 按定义 1.1，四个轴向邻点中有 $d(p)$ 个在图内。对于恒为 $c$ 的旧图，图内邻点贡献零差值，图外邻点各贡献 $-c$。所以

$$
(\widetilde T_\tau u)(p)=\bigl(1-\tau(4-d(p))\bigr)c.
$$

左上角至多有两个图内邻点，因而 $4-d(p)>0$。当 $\tau>0$ 且 $c>0$ 时，那里更新后的值严格小于 $c$，不能原样保留初图。这也说明，补零规则不能保证新值留在旧图的最小值和最大值之间：本题的旧图区间只有一个点 $c$。

另一方面，把补零规则展开，可得

$$
(\widetilde T_\tau u)(p)=(1-4\tau)u(p)+\tau\sum_{q\in N_*(p)}\widetilde u(q).
$$

若 $0\le\tau\le1/4$，则这五项的系数都非负，且总和是 $1$。图外的零也在 $[0,B]$ 内，所以这五个旧值都介于 $0$ 和 $B$ 之间。用各项的非负系数乘这两个界再分别相加，得到 $0\le(\widetilde T_\tau u)(p)\le B$。这与命题 1.5 中的加权平均论证相同，但这里的平均包含指定的图外值。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 令 $w^k=u^k-v^k$。在式（1.3）中，每个旧值的系数只取决于网格和步长，不取决于旧值本身。把 $u^k$ 和 $v^k$ 的更新式逐点相减，得到 $w^{k+1}=T_\tau w^k$。因此可以对差图使用命题 1.5。

若 $u^0(p)\le v^0(p)$ 对每个 $p$ 成立，则 $\max_{p\in G}w^0(p)\le0$。命题 1.5 保证以后各步的最大值不超过这个初始最大值，所以 $w^k(p)\le0$，也就是 $u^k(p)\le v^k(p)$。

对于任意两幅初图，令 $\delta=\max_{p\in G}|w^0(p)|$。初始时所有差值都在 $[-\delta,\delta]$ 内。由命题 1.5，它们在以后各步也都留在这个区间，因此 $|w^k(p)|\le\delta$。对 $p$ 取最大值即得所求不等式。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由命题 1.5，每一步的灰度都在 $[a_0,b_0]$ 内。因此，两种差值 $b_0-u^k(p)$ 和 $u^k(p)-a_0$ 始终非负。式（1.3）的系数之和为 $1$，故这两种差值也各自按式（1.3）更新。例如，把 $u^{k+1}(p)$ 从 $b_0$ 中减去，可以把 $b_0$ 按同一组权重分到各项中，得到

$$
b_0-u^{k+1}(p)
=(1-\tau d(p))(b_0-u^k(p))
+\tau\sum_{q\in N(p)}(b_0-u^k(q)).
$$

对 $u^{k+1}(p)-a_0$，把 $a_0$ 按同一组权重从各项中减去即可。

现在若某种差值在某个位置为正，下一步在原位置仍为正，因为中心系数至少为 $1-\tau D>0$。它在原位置的每个邻点处也变为正，因为原位置贡献了一项严格为正的值，权重为 $\tau>0$，其余项均非负。

初图非常数，所以 $a_0<b_0$。取到 $a_0$ 的位置使第一种差值 $b_0-u^0$ 为正，取到 $b_0$ 的位置使第二种差值 $u^0-a_0$ 为正。对每种差值，从各自这样的起点 $(i,j)$ 到任意目标 $(r,s)$，可以先改变行号再改变列号，每次沿一条网格边走一步，始终留在 $G$ 内。路径长度为 $\ell=|r-i|+|s-j|\le m+n-2$。沿路径归纳，第 $t$ 步时，走过 $t$ 条边到达的位置已有正差值；若路径长度为零，起点本来就有正差值。因此至多走 $\ell$ 步，目标位置上的差值就为正，且此后保持为正。两种差值都满足这个结论，故 $k\ge m+n-2$ 时，所有像素都严格介于 $a_0$ 和 $b_0$ 之间。

若允许 $\tau=1/D$，结论不再对所有网格成立。例题 1.7 的 $2\times2$ 图像在 $\tau=1/2$ 时，每步仍同时取到 $0$ 和 $1$，即使走过 $m+n-2=2$ 步也没有严格内缩。

</div>


## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 每个输出是当前值和前一个值的平均。循环边界使第一项为 $(2+4)/2=3$，其余四项为 $(0+2)/2=1,(1+0)/2=1/2,(3+1)/2=2,(4+3)/2=7/2$。故输出

$$
(3,1,1/2,2,7/2),
$$

总和为 $10$，等于原图。补零时第一项变为 $(2+0)/2=1$，其余不变，输出 $(1,1,1/2,2,7/2)$，总和为 $8$。在补零模型里，最后一格向其右侧分出的一半落到窗口外，没有出现在输出总和里。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 按 $k=0,1,2,3$ 依次有 $e^{-2\pi i k/4}=1,-i,-1,i$，所以

$$
(b_0,b_1,b_2,b_3)=(1,3/4-i/4,1/2,3/4+i/4).
$$

第 $1,3$ 项的模为 $\sqrt{10}/4>1/2$，故最小模是 $1/2$，由命题 2.3 逆算子的范数为 $2$。读数等于 $\mathbf1+\tfrac12 v$，其中 $v=(1,-1,1,-1)$，常值模式乘数为一，交替模式乘数为 $1/2$。逐个倒算，原图为 $\mathbf1+v=(2,0,2,0)$。用空间平均式复算也会得到给定读数。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 每个位置的方程是 $u_j+u_{j-1}=4$。令 $u_0=2+t$，则 $u_1=2-t,u_2=2+t,u_3=2-t$，而首尾方程也满足。所有实解恰为

$$
(2+t,\,2-t,\,2+t,\,2-t),\qquad t\in\mathbb R .
$$

非负等价于 $2+t\ge0$ 且 $2-t\ge0$，即 $-2\le t\le2$。自由参数正是卷积乘子为零的交替模式；非负要求虽缩小了参数区间，却没有让它只剩一个点。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 等权平均给

$$
b_k=\frac{1+e^{-2\pi i k/N}}2
=e^{-\pi i k/N}\cos(\pi k/N).
$$

所以其模为 $|\cos(\pi k/N)|$。它只有在 $k=N/2$ 时才会为零，而奇数 $N$ 不允许这样的整数 $k$。距离 $N/2$ 最近的两个整数是 $(N-1)/2,(N+1)/2$；相位角与 $\pi/2$ 相差 $\pi/(2N)$。因为在 $[0,\pi]$ 内 $|\cos|$ 随离 $\pi/2$ 的距离增大而增大，最小模就是 $\sin(\pi/(2N))$。逆算子范数为其倒数，由 $\sin x\le x$ 至少是 $2N/\pi$，随奇数 $N\to\infty$ 发散。这说明每个矩阵都可逆，不等于整个矩阵族有同样的抗噪能力。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 用模 $N$ 的换元 $s=j-r$，

$$
\langle w,Bu\rangle
=\sum_{j,r}\overline{w_j}h_r u_{j-r}
=\sum_s \overline{\left(\sum_r h_r w_{s+r}\right)}u_s.
$$

实权重可以移进共轭，所以 $(B^*w)_s=\sum_r h_r w_{s+r}$，确实把原位移方向反过来了。作用在 $\phi_k$ 上时，它的乘子为 $\sum_r h_r e^{2\pi i kr/N}=\overline{b_k}$，故 $B^*B$ 乘子为 $|b_k|^2$。前者和 $B$ 的零乘子在完全相同的指标上，故零空间相同；也可由 $\langle u,B^*Bu\rangle=\|Bu\|_2^2$ 看出这点。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** $B$ 在常值模式上乘 $1$，在交替模式上乘 $5/8-3/8=1/4$。按式 (3.2)，常值读数 $2$ 变为 $2/(1+1/16)=32/17$，交替读数 $3/8$ 变为

$$
\frac{1/4}{(1/4)^2+1/16}\cdot\frac38
=2\cdot\frac38=\frac34.
$$

所以 $u_\lambda=(32/17)\mathbf1+(3/4)v$。直接求逆不压低常值，且把交替读数乘 $4$，得 $2\mathbf1+(3/2)v$。两种估计拟合相同的数据方向，但前者主动减弱了交替部分对数据的响应。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 在交替模式上，式 (3.2) 的数据乘数是 $(1/4)/(1/16+1/16)=2$。因此估计图的改变量是 $2\epsilon v$，其范数为 $2|\epsilon|\|v\|_2$；读数的扰动范数为 $|\epsilon|\|v\|_2$。比例为 $2$，而 $1/(2\sqrt\lambda)=1/(2\cdot1/4)=2$，故取到上界。正好取等号的原因是该乘子的模 $1/4$ 等于 $\sqrt\lambda$，不是所有频率的扰动都会被放大两倍。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 两张图只含 $5/2$ 和 $7/2$，均严格为正。归一卷积保常值，而等权平均使 $Bv=0$，所以二者的共同读数是 $3\mathbf1$。对同一个读数，任何确定的估计只能返回同一个 $\widetilde u$。由三角不等式，

$$
2=\|v\|_2=\|u_+-u_-\|_2
\le\|\widetilde u-u_+\|_2+\|\widetilde u-u_-\|_2 .
$$

至少一项不小于 $1$。选 $\widetilde u=3\mathbf1$，两项都恰为 $\frac12\|v\|_2=1$，故对这两个候选下界可以达到。这个论证不依赖具体的估计方法，只依赖数据对两个候选完全相同。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 周期差分在常值模式上的乘子为零，因此 (3.5) 还给常值 $2$。交替模式的差分乘子为 $1-(-1)=2$，模平方为 $4$，故这一项的正则系数 $\lambda|d_k|^2=(1/64)4=1/16$。代入 (3.5) 仍得交替幅值 $3/4$，所以 $u_\lambda^D=2\mathbf1+(3/4)v$。

这不意味着两种方法是同一算子。常值模式上，练习 3.1 把读数的系数乘 $16/17$，差分正则化把它原样保留；在 $k=1,3$ 时，$|d_k|^2=2$，差分惩罚项也不等于练习 3.1 中的 $1/16$。只是本题在交替模式上特意配成了同一个分母。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 对 (3.1)，式 (3.2) 的每个分母都因 $\lambda$ 趋于无穷，所以每个系数趋于零，由有限维 Parseval 等式，估计图趋于零。

对 (3.4)，当 $k\ne0$，$|d_k|>0$，同样有这些模式的系数趋于零。但 $k=0$ 恰有 $|d_0|=0,b_0=1$，故该系数始终等于 $\widehat y_0$。合成的极限是 $\bar y\mathbf1$，其中 $\bar y=\widehat y_0/\sqrt N=N^{-1}\sum_j y_j$。一个准则要求整幅估计的幅度尽量小，另一个只要求它尽量平坦；只有读数平均本来为零时，两种极限才相同。

</div>


## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 边流容量为二，$D^\top p=(-p,p)$。取 $p_*=2$，给出 $u_*=(3,5)$，第二像素仍较亮，所以这条边的正向饱和满足 (4.4)。对候选 $u=(2,6)$，有 $F_y(u)=1+2\cdot4=9$。两组对偶值分别为
$$
L_y(1)=6-1=5,\qquad L_y(2)=12-4=8.
$$
故间隙分别是 $4$、$1$，给的距离上界是 $\sqrt8$、$\sqrt2$。这里 $F_y(u_*)=8$，第二组已经给出精确的目标误差一；真实距离恰是 $\sqrt2$。第一组流可行，却没有配得上同样紧的下界。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 由 (4.7)，若全图恒定只能取 $\overline y$。将 $D^\top p=y-\overline y\mathbf 1$ 在 $A$ 上求和，内部边抵消、外部两端都不在 $A$ 的边不出现，只有穿过 $\partial A$ 的边以正或负号出现。用 $|p_e|\le\lambda a_e$ 即得题设界。

在星形图中，令每条边从中心 $o$ 指向叶 $\ell$，边权记 $a_{o\ell}$。对单个叶子使用切边界，必要条件是每个 $\ell$ 有 $|y_\ell-\overline y|\le\lambda a_{o\ell}$。若都成立，取 $p_{o\ell}=y_\ell-\overline y$。各叶净流入就是所需残差；中心的净流入为 $-\sum_\ell(y_\ell-\overline y)=y_o-\overline y$。候选常值图所有边差都是零，所以 (4.4) 的第二条也成立。条件充分，因此融合门槛是 $\max_\ell |y_\ell-\overline y|/a_{o\ell}$。只有中心而没有叶子时条件为空，图从始至终已经是常值。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 若 $u=0$，须有 $D^\top p=y$。沿题给的边序，三个方程是
$$
-p_{12}+p_{31}=1,\qquad p_{12}-p_{23}=-1,\qquad p_{23}-p_{31}=0.
$$
所以 $p_{23}=p_{31}=s,\ p_{12}=s-1$。条件 $|s|\le\lambda,\ |s-1|\le\lambda$ 有解当且仅当 $\lambda\ge1/2$，在门槛处 $s=1/2$。此时像素的所有差都为零，故容量条件就是最后所需的条件。对于 $\lambda=1$，所有 $s\in[0,1]$ 都可行；改变 $s$ 就是在三条边上一起加一股环流，不改变净流入或最优图。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 集合 $C_\lambda=D^\top B_\lambda$ 不变，取 $Wy$ 在该集合上按 $\|v\|_{W^{-1}}^2=v^\top W^{-1}v$ 度量的投影 $v_*$。一阶投影不等式为 $(y-W^{-1}v_*)^\top(v-v_*)\le0$。因此令 $u=y-W^{-1}v_*$ 时，$v_*$ 仍实现方向 $u$ 的支持函数。取 $D^\top p=v_*$ 的可行 $p$，得
$$
W(u-y)+D^\top p=0,\qquad
p_e(Du)_e=\lambda a_e|(Du)_e|.
$$
反过来，有这套证书时，任意 $z$ 的目标不小于用 $\langle D^\top p,z\rangle$ 代替正则项得到的二次函数，且在 $z=u$ 时相等。完成平方给出至少为 $\tfrac12\|z-u\|_W^2$ 的目标差，故证书充分。在连通分量上对第一式求和，边流净贡献抵消，得到 $\sum w_xu_x=\sum w_xy_x$；除以该分量的总权即知加权均值守恒。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 只需比较 $\lambda_2>\lambda_1$。写 $u_i=u_{\lambda_i}$、$Q_i=\tfrac12\|u_i-y\|_2^2$、$V_i=\operatorname{TV}(u_i)$。两次最小化分别给
$$
\lambda_1(V_1-V_2)\le Q_2-Q_1\le\lambda_2(V_1-V_2).
$$
于是 $V_1\ge V_2$，并因 $\lambda_1\ge0$ 得 $Q_2\ge Q_1$。同样两次比较若改为使用 (4.5) 的定量界，两个 $\tfrac12\|u_1-u_2\|_2^2$ 相加后得
$$
\|u_1-u_2\|_2^2\le(\lambda_2-\lambda_1)(V_1-V_2).
$$
由三角不等式，$V_1-V_2\le\operatorname{TV}(u_1-u_2)$。而 $|(Dz)_e|\le\sqrt2\|z\|_2$ 逐边成立，所以 $\operatorname{TV}(z)\le\sqrt2(\sum_e a_e)\|z\|_2$。除以非零的 $\|u_1-u_2\|_2$ 即得所求，若两解已相同则本来就成立。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 累计位置为 $(0,2,3)$，累计读数为 $(0,0,6)$。连起来的直线斜率为 $2$，在第一个内点的高度为 $4$，所以由 (5.3) 或推论 5.4，融合门槛是 $\lambda=4$。当 $0\le\lambda<4$ 时，唯一的内点取上壁 $U_1=\lambda$。斜率为
$$
u_1=\lambda/2,\qquad u_2=6-\lambda,
$$
满足 $u_1<u_2$，与上壁处的规则相符；其中 $\lambda=0$ 时节点本来已被锁死。达到或超过门槛时，取直线即 $u_1=u_2=2$。结果不是两读数的普通平均，而是按量测权重计算的平均。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 原累计折线的两个内节点是 $Y_1=0,\ Y_2=h$。全段并平时斜率是 $h/3$，其两个残差是 $+h/3,-h/3$，所以门槛为 $\lambda_*=h/3$。若 $0\le\lambda<h/3$，令 $p_1=+\lambda,\ p_2=-\lambda$，由 (5.2) 得
$$
u=(\lambda,\ h-2\lambda,\ \lambda).
$$
中间点严格较亮，故第一个跳变配正容量、第二个配负容量，证书成立。若 $\lambda\ge h/3$，解为 $(h/3,h/3,h/3)$，边流为 $p_1=h/3,\ p_2=-h/3$。在刚达到门槛时，两个内节点都触壁，但坡度完全一样，没有一次跳变。接触规则里的斜率不等号是非严格的，不能据贴壁就推断有边。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 每条边的容量单独变为 $|p_i|\le\lambda_i$，且非零跳变时对应的符号端点变为 $\pm\lambda_i$。所以累计管道在节点 $i$ 的约束为 $|U_i-Y_i|\le\lambda_i$；而两端固定不变。若 $\lambda_i=0$，只能取 $U_i=Y_i$，该坐标没有可行的一阶位移；在边流证书中 $p_i(u_{i+1}-u_i)=0=\lambda_i|u_{i+1}-u_i|$ 自动成立，故没有斜率符号要求。

题中原累计值是 $(0,5,5,9)$。边一的容量为零，取 $U_1=5$；边二取上壁 $U_2=6$，加上 $U_0=0,U_3=9$，斜率是 $(5,1,3)$。在第二个内点确实向上跳，且它的 $p_2=+1$；第一个内点向下跳，容量零的边不限制它。两条证书均成立，该解唯一。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 总平均 $\overline y=(ma+nb)/(m+n)$，常斜率的累计折线在接口的偏移为
$$
\Lambda_* = m(\overline y-a)=\frac{mn}{m+n}(b-a).
$$
在左段这个偏移从零线性增到 $\Lambda_*$，在右段再线性回落到零，故它是最大绝对偏移。由推论 5.4，融合门槛是 $\lambda_*=\Lambda_*$。若 $0\le\lambda<\Lambda_*$，候选左、右高度为
$$
a+\lambda/m,\qquad b-\lambda/n.
$$
计算前缀残差，左段是 $p_j=j\lambda/m$（$0\le j\le m$），右段是 $p_{m+j}=\lambda(1-j/n)$（$0\le j\le n$）。容量处处满足，左、右段都没有内部跳变，接口因 $\lambda<\Lambda_*$ 仍向上跳，且接口边流恰为正容量 $\lambda$。因此这组候选满足 (5.2)，两段确实分别为常值，而非仅在两参数子空间里最优。跳幅比原台阶少 $\lambda(1/m+1/n)$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 原累计折线是 $Y=(0,0,3,4,6)$。按前两个接触条件取 $U_1=1/2,\ U_2=5/2$。若第三个内点不接触，则第二个内点至右端之间必须保持同一斜率，故 $U_3=(5/2+6)/2=17/4$。折线及斜率为
$$
U=(0,\tfrac12,\tfrac52,\tfrac{17}4,6),\qquad
u=(\tfrac12,2,\tfrac74,\tfrac74).
$$
在第一个点斜率从 $1/2$ 升到 $2$，配 $p_1=+1/2$；第二个点降为 $7/4$，配 $p_2=-1/2$；第三点 $p_3=1/4$ 在两壁之间，斜率不变。因此假设自洽，折线由定理 5.1、命题 5.3 确定为最短，长度是
$$
\sqrt{1+(1/2)^2}+\sqrt{1+2^2}+2\sqrt{1+(7/4)^2}
=\frac{3\sqrt5+\sqrt{65}}2 .
$$
落在管内只表示可行。若某个节点的坡度变化与接触规则相反，在该坐标存在一个可行的下降方向，就不能把整条线当作最优结果。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 固定 $x$，设 $\mu_i=\mu_i(x)$。泊松计数的均值和方差都为 $t\mu_i$，故 $Y_i/t$ 的均值是 $\mu_i$、方差是 $\mu_i/t$。给定 $\epsilon>0$，由 Chebyshev 不等式和并集界，
$$
\mathbb P\!\left(\max_{1\le i\le m}|Y_i/t-\mu_i|\ge\epsilon\right)
\le\sum_i\frac{\mu_i}{t\epsilon^2}\longrightarrow0 .
$$
因此有限个像素的读数率同时逼近期望。总计数 $\sum_iY_i$ 的均值为 $t\sum_i\mu_i$，由条件独立知方差也是 $t\sum_i\mu_i$；求总方差的这一步确实用到协方差为零。若不先固定强度、还将强度当作随机量，就不能直接把这两种波动合并成同一个泊松均值。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 因 $a>0$，选择 $x\ge0$ 等价于选 $\mu\ge b$。若 $y>0$，函数 $d(y,\mu)$ 对正均值的导数为 $1-y/\mu$，在 $y$ 以下递减、在 $y$ 以上递增，所以允许区间上唯一的最小点为 $\max(y,b)$。若 $y=0$，损失就是 $\mu$，也在区间的最左点 $b$ 取得最小值。因此
$$
\widehat x=\frac{\max(0,y-b)}{a}.
$$
$y=0$ 不要求背景期望也为零，而 $y<b$ 只意味着最大似然的非负估计在边界取零，不能据此产生负强度。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 直接解 $Hx=y$ 给 $x=(13,-3)^{\mathsf T}$，不是允许的非负强度。试取 $x=(10,0)^{\mathsf T}$，有 $\mu=(15/2,5/2)^{\mathsf T}$、$r=(6/5,2/5)^{\mathsf T}$，所以
$$
g=H^{\mathsf T}(\mathbf1-r)=\begin{pmatrix}0\\2/5\end{pmatrix}.
$$
第一强度严格正且梯度为零，第二强度取零且梯度为正；式 (6.3) 全部成立。两处观测都为正，$H_I=H$ 可逆，故这是唯一最优点。这里不能只把线性解的负项剪到零，因为改变第二分量也会改变第一行和第二行的预测，第一分量需要一起调整。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 两个数据分布相同，意味着每个边际分布相同，因而它们的均值相同；反过来，所有均值相同且像素按模型独立，就给相同的联合分布。故可辨认性等价于 $x\mapsto Hx+b$ 在非负域单射。列满秩显然保证这一点；若存在 $h\ne0$ 且 $Hh=0$，取一个足够大的逐项正向量 $x$，使 $x+h$ 仍非负，就找到两个不同向量的相同均值。

另在 $H=I_2$ 的模型中，损失是 $d(2,x_1)+x_2$，前一项唯一在 $x_1=2$ 取最小，后一项在非负轴唯一由 $x_2=0$ 最小化。故解唯一为 $(2,0)^{\mathsf T}$，尽管 $H_I=(1,0)$ 不列满秩。这里约束边界与零计数的线性项共同给出唯一性，不需要沿第二坐标有严格曲率。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 第一例取一个观测、两个分量，$H=(1,0),b=0,y=1$。损失仅为 $d(1,x_1)$，最小点集合是 $\{(1,s):s\ge0\}$，非空但无界。第二列看不见，正是列和 $c_2>0$ 条件失效。

第二例取单分量、两观测，$H=(1,0)^{\mathsf T},b=(0,0)^{\mathsf T},y=(0,1)^{\mathsf T}$。唯一列的和为 $1$，并无不可见的强度分量，但第二像素永远是零均值，出现正计数的概率为零。于是对任何 $x\ge0$ 都有 $D(x)=+\infty$，坏掉的是至少存在一个有限候选点的条件。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 对恒等响应，$c_j=1$、$\mu_j(x)=x_j$。若 $y_j>0$，有限损失保证 $x_j>0$，更新为 $x_j^+=x_j(y_j/x_j)=y_j$。若 $y_j=0$，式 (7.1) 在该坐标的和为空，给 $x_j^+=0$，即使旧值也是零也不需要算 $0/0$。而 $x_j=0,y_j>0$ 时损失无穷大，不能先定义那个比值再声称迭代从该点有效。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 旧均值是 $(3,3)^{\mathsf T}$，列和 $(c_1,c_2)=(3,1)$，故
$$
x_1^+=\tfrac13(2\cdot1+1\cdot4/3)=10/9,\qquad
x_2^+=4/3.
$$
新来源总期望是 $3(10/9)+4/3=14/3$。两个背景份额都是 $1/3$，所以暂时分给背景的计数合计 $3/3+4/3=7/3$，总观测 $7$ 减去 $7/3$ 正好是 $14/3$。由于列和不同，新强度的普通和不是这个计数总量。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 记 $T(x)=yx/(x+b)$。若 $y>0$，正初值在每轮后都保持正，而且
$$
T(x)-x=\frac{x(y-b-x)}{x+b}.
$$
当 $y>b$，正固定点为 $s=y-b$，$T$ 单调增加且 $T(s)=s$。从 $0<x<s$ 起，每轮增加但不越过 $s$；从 $x>s$ 起，每轮下降且不低于 $s$。序列都有极限，连续性使它为固定点；由正的下界排除 $0$，故极限为 $s$。从 $s$ 起则恒定。当 $0<y<b$，所有正值都下降，有限极限只能是非负固定点 $0$。当 $y=b$，对于正的迭代值，
$$
\frac1{x^{(k+1)}}=\frac1{x^{(k)}}+\frac1b,\qquad
x^{(k)}=\frac{b\,x^{(0)}}{b+kx^{(0)}}\longrightarrow0.
$$
最后 $y=0$ 时更新公式的和为空，从第一轮起就恒为零。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 此时 $\mu=(6,2)^{\mathsf T}$，$r=(1/3,3)^{\mathsf T}$。第一列与 $r$ 的内积为 $(3/4)(1/3)+(1/4)3=1$，所以第一项不变；第二项原为零，乘法仍给零。但第二列与 $r$ 的内积为 $(1/4)(1/3)+(3/4)3=7/3$，即 $g_2=1-7/3=-4/3<0$。向上抬一点第二分量会降低损失，此固定点不是最优点。$x=(0,8)^{\mathsf T}$ 恰好给 $\mu=y$，损失为零，且 $H$ 可逆，因此它是唯一全局最小点。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 对任意两次相邻更新的第 $j$ 个坐标，因各坐标不超过 $M$，
$$
|x_j^{(k+1)}-x_j^{(k)}|^2
\le4M\bigl(\sqrt{x_j^{(k+1)}}-\sqrt{x_j^{(k)}}\bigr)^2 .
$$
先按 $j$ 求和，再用式 (7.4) 和 $c_j\ge c_{\min}$，上界为 $(4M/c_{\min})(D(x^{(k)})-D(x^{(k+1)}))$。从零轮累加，右边望远镜求和，再用 $D\ge0$ 得到所给的无穷级数界。

平方可求和不同于步长本身可求和，不能据此证明序列是 Cauchy 列。例如可让一个有界序列在第 $j$ 段分 $2^j$ 个等步从 $0$ 走到 $1$ 或反向走，奇偶段交替。每段的步长平方之和是 $2^{-j}$，全程也可求和，但序列无限次回到 $0$ 与 $1$。要证明具体迭代整列收敛，还需用它的固定点结构或最优解唯一性等额外信息。

</div>


## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**8.1** 由于 $|sn_\alpha+tn_\alpha^\perp|^2=s^2+t^2$，
$$
Rf(\alpha,s)=e^{-as^2}\int_{\mathbb R}e^{-at^2}dt=\sqrt{\frac{\pi}{a}}\,e^{-as^2}.
$$
用本章的 Fourier 规范，一维高斯的变换是 $\sqrt{\pi/a}\,e^{-\sigma^2/(4a)}$，故 $\widehat{Rf}(\alpha,\sigma)=(\pi/a)e^{-\sigma^2/(4a)}$。另一方面二维高斯按坐标分离，给 $\widehat f(\xi)=(\pi/a)e^{-|\xi|^2/(4a)}$，在 $\xi=\sigma n_\alpha$ 处取同一个值。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**8.2** 分解 $z=(z\cdot n_\alpha)n_\alpha+(z\cdot n_\alpha^\perp)n_\alpha^\perp$。代入线积分后，在 $t$ 变量平移 $z\cdot n_\alpha^\perp$，因此 $Rf_z(\alpha,s)=Rf(\alpha,s-z\cdot n_\alpha)$。总积分用正交换元得到 $\int Rf(\alpha,s)ds=\int_{\mathbb R^2} f(x)dx$。第一矩中同一换元把 $s$ 改成 $x\cdot n_\alpha$，故
$$
\int s\,Rf(\alpha,s)ds=n_\alpha\cdot\int_{\mathbb R^2}x f(x)dx.
$$
当 $\int |f(x)|(1+|x|)\,dx<\infty$ 时，这两次交换都正当。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**8.3** 改变 $s$ 的符号在 Fourier 空间反转 $\sigma$，故 $\widehat{Rf}(\alpha+\pi,\sigma)=\widehat{Rf}(\alpha,-\sigma)$。乘子 $|\sigma|$ 是偶函数，换元再取逆变换便有 $g_{\alpha+\pi}(s)=g_\alpha(-s)$。因 $n_{\alpha+\pi}=-n_\alpha$，两角在 $x$ 的反投影项实际相同：
$$
g_{\alpha+\pi}(x\cdot n_{\alpha+\pi})=g_\alpha(x\cdot n_\alpha).
$$
所以整周积分是半周积分的两倍，前因子应为 $1/(4\pi)$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**8.4** 上界是 $M/B+\delta\sqrt{B/(2\pi)}$。让 $M/B$ 与 $\delta\sqrt B$ 同阶，选 $B=(M/\delta)^{2/3}$。代入得
$$
\|f_B^e-f\|_2\le\left(1+\frac1{\sqrt{2\pi}}\right)M^{1/3}\delta^{2/3}.
$$
这不是声称 $B$ 恰为上界的精确最优值，而是在两个误差来源之间取得同一个量级。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**8.5** 在线积分内把平行坐标平移 $x\cdot n_\alpha^\perp$，得到 $\int f(x+t n_\alpha^\perp)\,dt$。令 $y=x+t n_\alpha^\perp$，随着半周法向和有符号的 $t$ 变化，除零点外每个 $y$ 出现一次，Jacobian 是 $|t|=|x-y|$。于是
$$
B_0f(x)=\int_{\mathbb R^2}\frac{f(y)}{|x-y|}\,dy .
$$
对 Schwartz 函数，原点型奇性在二维可积，远处由快速衰减控制。取高斯在 $x=0$，用练习 8.1 得 $B_0f(0)=\pi\sqrt{\pi/a}$，而 $f(0)=1$ 与 $a$ 无关。因而不存在一个固定乘法常数能在所有 $a>0$ 上改正这件事；缺的是频率滤波，不是单独一个常数。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 令 $f=\partial_{n_{\alpha_1}^\perp}\cdots\partial_{n_{\alpha_m}^\perp}\varphi$。这些常系数导数可交换；在第 $i$ 个方向，将对应导数移到最外层，在积分直线内便是对 $t$ 的总导数。其原函数沿该直线紧支撑，故投影恒为零。另一方面
$$
\widehat f(\xi)=i^m\left(\prod_{i=1}^m \xi\cdot n_{\alpha_i}^\perp\right)\widehat\varphi(\xi).
$$
$\widehat\varphi(0)=\int\varphi\ne0$，所以在零点的小邻域中仍不为零；有限条直线没有覆盖任何开球，故可在该邻域挑到使所有内积非零的 $\xi$。于是 $f\ne0$。有限角列表并不含任何开角区间，故不与定理 9.1 矛盾。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 取非零非负实光滑小凸起 $\psi$，支撑在以 $(0,1)$ 为中心、半径 $1/4$ 的球内。它和它的反射球都不与 $\overline{\mathcal C_I}$ 相交。令 $\widehat f(\xi)=\psi(\xi)+\psi(-\xi)$，是实偶的光滑紧支撑函数，故其逆变换是非零实 Schwartz 函数；实性也可直接看出正弦项成对抵消。它的频谱在可见域及原点为零，故切片定理给零投影。若 $f$ 紧支撑，这将与定理 9.1 比较 $f$ 和零函数所得的唯一性矛盾。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 取光滑紧支撑的非负 $b$，在 $\operatorname{supp}\varphi$ 上至少等于 $\sup|\varphi|$，例如用一个在该紧集附近取一的光滑截断乘这个常数。令 $g_N^\pm=b\pm f_N$。由于 $|f_N|\le|\varphi|$，二者非负，且支撑都包含在同一个紧集中。差正好为 $2f_N$；由（9.1）知，投影差在可见数据的 $L^2$ 范数中趋于零，图像差在 $L^2$ 中却趋于 $\sqrt2\|\varphi\|_2>0$。故单靠非负性不能得到所要求的连续逆。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 由命题 9.4 与二维 Plancherel，
$$
\|(f_N)_{\rm vis}\|_2^2=(2\pi)^{-2}
 \int_I\int_{\mathbb R}|\widehat{Rf_N}(\alpha,\sigma)|^2\,|\sigma|\,d\sigma\,d\alpha .
$$
定理 9.3 证明给 $|\widehat{Rf_N}|\le C_K(1+N+|\sigma|)^{-K}$。带 $|\sigma|$ 权的积分至多为常数乘
$$
\int_0^\infty r(1+N+r)^{-2K}\,dr
=(1+N)^{2-2K}\int_0^\infty t(1+t)^{-2K}\,dt .
$$
取 $K>1$，最后积分有限，前因子趋于零；从而填零图趋于零，而（9.1）说明这组原图范数趋于正数。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 对任一阶数 $|\beta|\le j$ 的偏导，乘积公式把 $\partial^\beta f_N$ 写成固定的包络导数乘振荡项的和；每次落在振荡项上的导数至多给一个 $N$ 因子，故 $\|\partial^\beta f_N\|_2\le C_j N^j$。因此 $N^{-j}f_N$ 的 $H^j$ 范数有统一上界。又由（9.1），$\|u_N\|_2\ge cN^{-j}$ 对充分大的 $N$ 成立，而 $\|Ru_N\|_{\mathrm{data}}\le C_K N^{-j-K}$ 对任意整数 $K\ge1$ 成立（在本题数据域 $I$ 上）。若有题设估计，固定任意 $\eta>0$，选 $K$ 使 $\eta(j+K)>j$，代入后右边衰减严格更快，不能界住 $cN^{-j}$。这证明了这类 Hölder 型误差界的失败，不是否定紧支撑先验下的唯一性。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 设 $u=z\cdot n_\theta$，在投影积分中换元得 $Rf_z(\theta,s)=Rf(\theta,s-u)$。进一步换元，因此新矩依次为 $M_0$、$M_1+uM_0$、$M_2+2uM_1+u^2M_0$。写 $p=(M_1(0),M_1(\pi/2))$，则 $M_1(\theta)=p\cdot n_\theta$。当实图的 $M_0\ne0$ 时取 $z=-p/M_0$，得到新的一阶矩恒为零。该平移唯一，因为一个向量在这两个坐标方向上的投影已决定它。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 记 $m_{ab}=\int x_1^a x_2^b f(x)dx$。由投影二阶矩的表达，$m_{20}=M_2(0)$、$m_{02}=M_2(\pi/2)$，而 $M_2(\pi/4)=(m_{20}+m_{02})/2+m_{11}$，故 $m_{11}=M_2(\pi/4)-(m_{20}+m_{02})/2$。在 $3\pi/4$ 时混合项变号，得到 $M_2(3\pi/4)=M_2(0)+M_2(\pi/2)-M_2(\pi/4)$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 令 $g(\theta,s)=\cos((m+2)\theta)\partial_s^m e^{-s^2}$。两种反转 $\theta\mapsto\theta+\pi$、$s\mapsto-s$ 都乘上 $(-1)^m$，故满足对径对称，各混合偏导也快速衰减。对每个 $j<m$，把 $m$ 次导数全移到 $s^j$ 上，边界项因高斯衰减消失，故 $M_j=0$。而 $j=m$ 时同样的分部积分给 $M_m=(-1)^m m!\sqrt\pi\cos((m+2)\theta)$。其角阶 $m+2$ 超过 $m$，不可能是 $m$ 次齐次多项式的圆周限制。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** $g$ 兼具距离偶性和 $\pi$ 角度周期，满足对径对称。由于两次分部积分，$M_0=M_1=0$；对 $j\ge2$ 得 $M_j=j(j-1)(A+B\cos2\theta)\int s^{j-2}e^{-s^2}ds$。奇数 $j$ 时系数为零；偶数 $j\ge2$ 的角阶 $0,\pm2$ 均允许。令 $q(x)=\pi^{-1/2}e^{-|x|^2}$，则直接作线积分得 $Rq=e^{-s^2}$。对
$$
f=(A+B)\partial_{x_1}^2 q+(A-B)\partial_{x_2}^2 q
$$
应用切片定理，其投影的 $s$-Fourier 变换等于 $-\sigma^2(A+B\cos2\theta)\widehat{Rq}(\theta,\sigma)$，也就是 $g$ 的变换。从一维 Fourier 唯一性得 $Rf=g$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 从 $M_j(\theta+\pi)=(-1)^jM_j(\theta)$ 可知，非零角模的阶数必与 $j$ 同奇偶。又因为 $M_j$ 的角模不超过 $L$，当 $j\ge L$ 时，它们的绝对值都不超过 $j$，故恰落在齐次性允许的列表中。这就把剩余条件全并入对径对称和带宽假设。当 $L=0$ 时，每个圆柱 Schwartz 的偶函数 $g(s)$ 作为与角度无关的数据都可以实现；原图由定理唯一，并因其二维 Fourier 变换只依赖 $\rho$ 而具有圆对称性。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 由切片定理，唯一一张投影的正频率是 $e^{-\rho^2}$。在圆对称类中这已经给出每个圆上的全体频谱，命题 11.1 中也只有 $a_0$ 存在。分别对 $\xi_1,\xi_2$ 作高斯逆变换得 $f(x)=(4\pi)^{-1}e^{-|x|^2/4}$。常数亦可用 $\int_{\mathbb R^2} f=1=\widehat f(0)$ 核对。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 写 $A(\rho)=\rho^2 e^{-\rho^2}$。$N=1$ 的样本在 $0,\pi$，角因子都为 $1$，所以 $F_1=A$。$N=2$ 时 $2\equiv-2\pmod4$，原来 $2,-2$ 模的系数各为 $A/2$，混叠到代表 $-2$ 后变成 $A$，故 $F_2=Ae^{-2i\theta}$。它在格点上与 $A\cos2\theta$ 相等，但在 $\theta=\pi/4$ 给 $-iA$ 而不是真值 $0$。$N=3$ 时两个模式都包含在集合中且无混叠，故 $F_3=A\cos2\theta$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 角阶 $2N$ 在网格上等同常数，故 $F_N=A(\rho)$。设 $Q^2=(2\pi)^{-1}\int |A(\rho)|^2\,\rho\,d\rho>0$。角 Parseval 和平面 Plancherel 给 $\|f_N-f\|_2=\sqrt2\,Q$，因为误差恰有两项互相正交的角模；而 $D_\gamma(f)=(2N)^\gamma Q$。所以比值为 $\sqrt2\,(2N)^{-\gamma}$。除以 $(2N)^\gamma Q$ 使半范数为 $1$，仍有该量级的误差。取 $N\to\infty$ 即排除任何统一的更快代数阶。这些频谱在原点邻域恒为零且光滑紧支撑，故逆变换确是 Schwartz 图像。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 仍取上题的 $A,Q$，写 $H_M=\sum_{\ell=1}^M1/\ell$，令
$$
\widehat f^{(M)}(\rho n_\theta)=
 \frac{A(\rho)}{\sqrt{H_M}}\sum_{\ell=1}^M \frac{e^{i2N\ell\theta}}{\ell}.
$$
每幅图是 Schwartz，且 $D_{1/2}(f^{(M)})^2=(Q^2/H_M)\sum_{\ell=1}^M(2N\ell)/\ell^2=2NQ^2$。另一边 $\|f^{(M)}\|_2^2=(Q^2/H_M)\sum_{\ell=1}^M1/\ell^2$ 有界。所有角模的离散代表都是 $0$，故插值频谱为 $A\sqrt{H_M}$，其平面逆变换范数为 $Q\sqrt{H_M}\to\infty$。所以把定理中的 $\gamma>1/2$ 换成 $\gamma=1/2$，统一估计不能成立。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 取非零实偶、光滑的 $\widehat e_0$，支撑在 $B-\epsilon<|\sigma|<B$ 内。其逆变换给实 Schwartz 噪声。对 $N=1$ 使用命题的平方范数恒等式，积分支撑上 $\rho\ge B-\epsilon$，由一维 Plancherel 得平方范数至少为 $(B-\epsilon)\|e_0\|_2^2/2$。因 $\delta_1^2=\pi\|e_0\|_2^2$，结论成立。令 $\epsilon\downarrow0$，说明带限噪声算子的范数恰是 $\sqrt{B/(2\pi)}$，不能统一换成更小常数。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 第一条相位是 $e^{-2\pi i(2h_1)}=e^{-2\pi i/4}$，故 $2h_1\equiv1/4\pmod1$，得 $h_1=1/8$ 或 $5/8$。第二条给 $h_2=1/3$（模一）。所以共有 $(1/8,1/3)$ 和 $(5/8,1/3)$ 两个答案，差半个横向周期。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 新相位固定 $h_1+h_2$ 模一，因 $h_2=1/3$，它选出 $h_1=1/8$。从生成群看，$(1,1)-(0,1)=(1,0)$，加上原来的 $(0,1)$ 已生成 $\mathbb Z^2$。因此新频率不仅增加了一条检查，还打破了原先的半周期别名。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 零相位条件是 $2v_1\in\mathbb Z$ 与 $v_1+3v_2\in\mathbb Z$。模一可作 $v_1=0,1/2$ 两选；每一选的 $v_2=(j-v_1)/3$（模一），$j=0,1,2$，共六点。两个频率实线性独立，任取正的权重，$H$ 正定，故每个峰的 Hessian 都负定。局部尖峰与精确的六个全局等价对齐并不矛盾。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** $-\cos(2\pi(x-h))=\cos(2\pi(x-h-1/2))$，所以负增益与额外半周期位移不可区分。代进交叉系数时，除以模只会消掉 $|a|$，若 $a<0$ 仍留下一个 $-1$，相位多转半圈。要直接把相位解释成位移指数，就须规定增益为正或另行校正增益符号。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 频率 $(1,0)$ 给 $H$ 的第一对角项一，$(0,2)$ 给第二项 $(1/4)\cdot4=1$，所以 $H=I_2$、最小特征值一。加权误差和为 $0.01+(1/4)0.04=0.02$，代入 (12.2) 得 $\|v\|_2\le\sqrt{0.02/2}=0.1$ 个周期。这里说的是到选定真峰的距离；纵向加 $1/2$ 仍不改两个相位，所以理想模型里的两个全局等价位置并没有被消除。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 在四个非零点，$\mathbf f=1$，中心点为零；常数列处处为一。这两列在每一对相反点上的值相同，而梯度两列分别由 $(2,-2,0,0,0)$ 与 $(0,0,2,-2,0)$ 给出，和两亮度列均正交。故 $QG=G$，$S=G^{\mathsf T}G=8I_2$。位移两分量方差均为 $\sigma^2/8$，协方差为零。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** $G$ 的第一列全一、第二列全零。偏置未知时 $\mathbf1\in\operatorname{ran}B$，所以 $QG=0$，线性位移的两个分量均不可辨。若增益和偏置都已知，则不用扣亮度列，第一列非零，横向可辨、竖直仍无信息。真实模型也是 $a f(x-h)+b=a x_1+(b-a h_1)$，只要增益固定且偏置不限制，改变 $h_1$ 并补上相应偏置便能保持所有读数不变。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 局部的第一梯度列为 $c\mathbf f$，已经落在增益列的张成空间内；第二列为零，故去掉增益后的梯度矩阵没有位移信息。原式为 $a e^{c(x_1-h_1)}=(a e^{-c h_1})e^{c x_1}$，只出现增益和横向位移的一个乘积。任取另一个近邻 $h_1'$，把增益改成 $a'=a e^{c(h_1'-h_1)}>0$，所得读数逐点相同。偏置已知不能解决这种增益歧义。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 每一对相反点仍同权，梯度在对点处反号，故仍与亮度列 $W$-正交。横向列的加权平方和为 $1\cdot2^2+1\cdot2^2=8$，竖向为 $2\cdot2^2+2\cdot2^2=16$；两列无交叉，故 $S=\operatorname{diag}(8,16)$、最小特征值八。在 $\operatorname{Cov}\xi=\sigma^2W^{-1}$ 的设定里，位移协方差为 $\operatorname{diag}(\sigma^2/8,\sigma^2/16)$。如果只是数学上重加权而噪声本身并非这种协方差，不能套用同一个方差式。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 精确展开
$$
y(x)-f(x)=(a-1)|x|^2-2a\,x\cdot h+(b+a|h|^2).
$$
这里 $G$ 的各行是 $2x^{\mathsf T}$，所以恰是设计 $-G u+c\mathbf f+b'\mathbf1$，其参数为 $u=ah,c=a-1,b'=b+a|h|^2$。由练习 13.1 的正交性、$S>0$ 以及两亮度列独立，设计满秩，故精确拟合只能给这组参数。于是先取 $a=1+c>0$，再以 $h=u/(1+c)$ 恢复真正的位移。只有在这个二次图案中，二阶项恰是常数，可完全并入偏置；一般图案不能默认做同一精确校正。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 由 $\widehat f=f$ 并在极坐标积分，$\|f\|_2^2=\int_{\mathbb R^2}e^{-2\pi|x|^2}dx=1/2$，所以
$$
M_f(\rho,\varphi)=\sqrt2\,e^\rho e^{-\pi e^{2\rho}} .
$$
它只依赖半径，故旋转不改变读数。按式（14.4），$M_g(\rho,\varphi)=M_f(\rho+\ln s,\varphi)$；这个非零的全域 $L^2$ 函数没有非零径向周期，故唯一确定 $s$。平移的 Fourier 相位已经取模去除，正亮度又被能量归一化除掉，它们不能从 $M_g$ 中恢复。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 候选角必须使 $e^{im\theta}=1$ 对每个活跃 $m$ 成立；负频率只给共轭的相同约束。因 $\gcd(6,10,14)=2$，只有 $0,\pi$ 满足。若频率变成 $4,8$，则最大公约数为 $4$，角群为 $0,\pi/2,\pi,3\pi/2$。用最高活跃角频率直接作除数一般会给多余的假候选。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 由 $f\in L^1$，$\widehat f$ 在原点连续，且 $\widehat f(0)=\int f\ne0$。故存在 $c,r_0>0$，使 $|\widehat f(\xi)|\ge c$ 对 $|\xi|<r_0$ 成立。则在 $\rho<\ln r_0$、任意角的无限条带上，不加权幅度至少是 $c$，平方积分发散。对一般权 $e^{\alpha\rho}$，用 $r=e^\rho$ 换元，平方范数为
$$
\int_0^{2\pi}\int_0^\infty|\widehat f(r e_\varphi)|^2\, r^{2\alpha-1}\,dr\,d\varphi .
$$
二维的面积权是 $r$，要求所有频谱均保持原积分，便要两权在每个半径区间都相同；可用任意小环带上的非零光滑径向频谱检验。故 $2\alpha-1=1$，唯一 $\alpha=1$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 记 $u=e^\rho|\widehat g(e^\rho e_\varphi)|$、$v=e^\rho|\widehat{g+n}(e^\rho e_\varphi)|$。逐频率有 $||\widehat{g+n}|-|\widehat g||\le|\widehat n|$，由极坐标换元及 Plancherel 得 $\|v-u\|_2\le\|n\|_2$。且 $\|u\|_2=\|g\|_2$、$\|v\|_2>0$。用反三角不等式，
$$
\left\|\frac v{\|v\|_2}-\frac u{\|u\|_2}\right\|_2
\le\left|1-\frac{\|v\|_2}{\|u\|_2}\right|+\frac{\|v-u\|_2}{\|u\|_2}
\le\frac{2\|n\|_2}{\|g\|_2}.
$$
这就是所求。若 $\|n\|_2<\gamma_r\|g\|_2/4$，则幅度误差小于 $\gamma_r/2$，故命题 14.3 将全部最大相关点限制在所需的 $r$ 邻域；角的精度相对于真对称群计算。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 选一个非零非负函数 $\psi\in C_c^\infty((0,1))$，置 $B(\rho)=\psi(\rho)+\psi(\rho-2)$。规定频谱在 $\xi\ne0$ 为 $|\xi|^{-1}B(\ln|\xi|)$，原点为零。它实值偶对称、光滑且有紧支撑，支撑离原点正远；故逆 Fourier 变换 $f$ 为实值 Schwartz 函数，非零且在 $L^1\cap L^2$。它的单位圆柱幅度正比于 $B(\rho)$（与角无关）。由定理 14.2，整个读数没有非零径向对称；但 $0<\rho<1$ 时 $B(\rho+2)=\psi(\rho)=B(\rho)$，故仅观测该条带，两种候选完全一致。这个例子不是采样网格造成的，而是裁去频率范围本身造成的。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 两圆盘面积相等，且 $|f|^2$ 在两个盘上取 $1,4$，故
$$
m_f=\frac{p_1+4p_2}{5}=(2/5,0).
$$
旋转 $\pi/2$ 后为 $(0,2/5)$，放大两倍为 $(0,4/5)$。由式（15.2），$b=(4,5)-(0,4/5)=(4,21/5)$。若用灰度本身而不是能量平方做权，原点会选在另一个位置；本章的前后图像都需使用同一个质心定义。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** $f=\partial_{x_1}e^{-\pi |x|^2}$ 随 $x\mapsto-x$ 变号，所以 $|f|^2$ 偶对称且矩有限，$m_f=0$。由 Fourier 微分公式，$\widehat f(\xi)=2\pi i \xi_1 e^{-\pi|\xi|^2}$，也随 $\xi\mapsto-\xi$ 变号。因此 $U_{0,\pi}G_f=-G_f$，但取模后 $U_{0,\pi}M_f=M_f$。在正亮度增益下，变号后的复图像和原图不同，足以区别这两个候选。若允许运用亮度乘数 $-1$，则对空间图像先转半周得到 $-f$，再乘 $-1$ 又恢复 $f$；两个操作因子合并后造成确切歧义，所以第十五章将增益限制为正数有实质意义。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 复系数在纯角平移下也逐频率乘 $e^{-im\theta}$。因此同时需要 $e^{2i\theta}=e^{3i\theta}=e^{6i\theta}=1$。由于 $\gcd(2,3,6)=1$（甚至用 $3-2=1$ 即可），得 $e^{i\theta}=1$，稳定子只有恒等。若丢掉相位，实图像的幅度对称性仍至少包括 $\pi$，所以仅凭幅度无法达到相同的唯一方向。此处不必声称幅度只有这一种额外对称；模长有时还会引入更多。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 对整数频率，$e^{-2\pi i k\cdot\xi}=1$ 对任意 $k\in\mathbb Z^2$ 成立，所以这种整数平移不能被整数格频率区分。已知两个单位坐标方向均可测，则任意不可分辨的差 $k$ 的两个坐标必须分别为整数。参考频谱在 $(1,0)$ 处非零且连续，故对足够大的整数 $N$，在
$$
\xi_*=(1+\sqrt2/N,\sqrt3/N)
$$
处也非零。若该点也给相同相位，则 $k_1\sqrt2+k_2\sqrt3$ 是整数（乘 $N$ 并减去 $Nk_1$）。若两系数均非零，平方会使有理数等于一个有理部分加非零的 $\sqrt6$ 项，不可能；若一个系数为零，另一个有非零整数倍的 $\sqrt2$ 或 $\sqrt3$ 也不能为整数。故两坐标全零。这个结论用于无噪声的精确相位；仅证明唯一性，并不保证一点的测量误差能对无界位移给出统一辨认度。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 由式（15.2），
$$
|\widetilde b-b|
\le |\widetilde m_g-m_g|+s|\widetilde m_f-m_f|,
$$
因为旋转保持长度。若各幅图有已知半径和范数，可分别对这两项使用式（15.3）。

不受半径限制时，取一幅能量为一、质心在零的单位圆斑 $u$，另加一个幅度一、面积 $k^{-2}$ 的圆斑 $n_k$，圆心在 $(k^2,0)$，$k\ge2$，两者不交。则 $\|n_k\|_2=1/k\to0$，新总能量为 $1+k^{-2}$；质心却是 $(1,0)/(1+k^{-2})$，并不趋向零。远斑能量与其距离相乘仍为一，这正是仅控制无权 $L^2$ 误差所遗漏的量。

</div>
