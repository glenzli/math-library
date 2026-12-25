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

## 第十六章

[返回第十六章习题](16_pixel_quantization_and_gaussian_localization_information.md#习题)

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** 对格 $[\ell,u)$，换元后积分上下限是 $\ell-\theta,u-\theta$，其导数为 $\varphi_\sigma(\ell-\theta)-\varphi_\sigma(u-\theta)$。光点在中心时两端点到它距离相等，高斯偶对称使导数为零。在共用边界 $\theta$ 的左格，两项的差是 $\varphi_\sigma(-h)-\varphi_\sigma(0)<0$；右格给 $\varphi_\sigma(0)-\varphi_\sigma(h)>0$。两格的信号变化方向正好相反。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 在固定阈值位置 $\theta=t$ 时，左右概率各为 $1/2$，其位置导数为 $-\varphi_\sigma(0)$ 与 $\varphi_\sigma(0)$。信息是
$$
\frac{\varphi_\sigma(0)^2}{1/2}+\frac{\varphi_\sigma(0)^2}{1/2}
=4\varphi_\sigma(0)^2=\frac{2}{\pi\sigma^2}.
$$
因此只记录阈值一侧，保留了连续信息 $1/\sigma^2$ 的 $2/\pi$，比连续读数严格少。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 连续信息为 $1/\sigma^2=1/4$，而通用亏损上界为 $h^2/(4\sigma^4)=1/64$。故单位格信息满足 $15/64\le I_{h,\delta}(\theta)<1/4$。对题设的无背景完整格网曝光，总光子数均值为 $64$，将单位信息乘 $64$，得 $15\le I_{\rm total}<16$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 高斯位置得分 $S=(X-\theta)/\sigma^2$ 随 $X$ 严格上升。两相邻细格各有正概率，左格条件得分均值严格小于右格的条件得分均值：左格内取值几乎处处低于共用边界的得分，右格内则几乎处处高于它。合并后，在同一粗格内的两个细格得分均值不同，故它关于粗格的条件方差严格正。推论 16.3 给这份正条件方差恰是相应的信息亏损。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 定理 16.4 给 $D_h=h^2/(12\sigma^4)+o(h^2)$，而 $D_{h/2}=(h/2)^2/(12\sigma^4)+o(h^2)$，其首项非零，两式相除趋于四。由于首项的相位一致性，两个格网不必有相同的相对相位。通用界只给 $0<D_h\le h^2/(4\sigma^4)$，既没有匹配的下界，也不知道首项系数，不能单凭它推出某个比值极限。

</div>

## 第十七章

[返回第十七章习题](17_dithered_poisson_exposures_and_nuisance_information.md#习题)

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 格中心的信息趋零，格边界的信息趋于 $2/(\pi\sigma^2)$。三份曝光独立且总预算固定，边界上的两份合计占 $1/4+1/2=3/4$，故全信息的极限为
$$
F\cdot\frac34\cdot\frac{2}{\pi\sigma^2}=\frac{3F}{2\pi\sigma^2}.
$$
中间那张仍用了光子，只是其所有计数对名义位置的一阶敏感度在极限中消失。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 两个均值都为 $Ap+b$，位置列为 $(Ad,-Ad)^\top$，通量列为 $(p,p)^\top$。在权重 $1/(Ap+b)$ 下，它们的内积为零，因为两项大小相等、符号相反。因此扣除通量后仍保留全部位置列范数平方，等于 $2A^2d^2/(Ap+b)$。相同的已知背景给两个像素同样的方差权重，并不加入新的附带参数方向，所以没有打破这种正交。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 两份曝光同为 $f_1=f_2=1/2$。若导数都为 $1/8$，式（17.4）括号的第一项为 $1/16$，第二项为 $(1/8)^2/(1/4)=1/16$，故扣除后信息为零。若导数后一个取 $-1/8$，第一项仍为 $1/16$，而加权导数和变为零，故信息为 $A/16$。一般地，信息为零当且仅当位置列 $A f_j p_j'$ 与通量列 $f_jp_j$ 成比例；在所有保留像素的 $f_j,p_j$ 均正时，这就是 $p_j'/p_j$ 为同一常数。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 记周期函数 $I_{h,\delta}(\theta)=g(\delta-\theta)$。将 $\theta$ 增加 $h/N$ 使第 $e$ 项变为 $g(\delta_0+(e-1)h/N-\theta)$；把 $e-1$ 模 $N$ 重编号，只相差整周期 $h$，等权和不变。因此 $h/N$ 是信息的一个周期。周期较小并不等于没有起伏；例如 $N=1$ 且格较粗时，中心与边界的信息并不相同。命题 17.1 给出的是随 $N$ 增大的相位一致收敛，而不是任意有限平均已经精确等于常数。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 通量与背景的导数列分别为 $(p_1,p_2)^\top$ 和 $(1,1)^\top$。因为 $p_1\ne p_2$，这两列在线性空间 $\mathbb R^2$ 中独立，张成整个空间。因此任何位置导数列 $u$ 都在 $V$ 的列空间内，式（17.2）为零。两个原始像素仍各有正方差 $\lambda_j$；零的是位置变化在扣除两种可模拟它的变化以后留下的一阶信息，并不是原始计数没有噪声。

</div>

## 第十八章

[返回本章习题](18_edge_spread_projections_and_directional_mtf.md#习题)。

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 矩形面积 $8$，故内部密度为 $1/8$。把 $y$ 方向长度 $2$ 积掉，$L_{(1,0)}(u)=\frac14\mathbf1_{[-2,2]}(u)$；把 $x$ 方向长度 $4$ 积掉，$L_{(0,1)}(u)=\frac12\mathbf1_{[-1,1]}(u)$。水平的边扩展在 $s\le-2$ 为 $0$、在 $-2<s<2$ 为 $(s+2)/4$、在 $s\ge2$ 为 $1$。水平与竖直的 Fourier 模分别是 $|\operatorname{sinc}(4\nu)|$、$|\operatorname{sinc}(2\nu)|$。代 $\nu=1/4$ 得 $0$ 与 $2/\pi$。方向较宽的扩散损失了更多这一空间频率的对比。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 两轴方差直接从对角元读出 $4$、$1$。正对角法线 $(1,1)/\sqrt2$ 方差为 $(4+2+1)/2=7/2$，负对角 $(1,-1)/\sqrt2$ 为 $(4-2+1)/2=3/2$。一般若已由两轴得到 $\Sigma_{11},\Sigma_{22}$，正对角的法线方差减去 $(\Sigma_{11}+\Sigma_{22})/2$ 就是 $\Sigma_{12}$；若测的是负对角，则用同一个轴平均减去该方差。式 (18.4) 说明在高斯模型内，任一非零频率的无误差 MTF 在 $(0,1]$ 上可取对数反算这些方差。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 平移后的点扩散为 $p(\mathbf x-\boldsymbol\zeta)$。在法线积分中，切向位移可用积分变量平移完全吸收，只留下法向位移
$$
a=\mathbf n\cdot\boldsymbol\zeta=\frac{3}{10}+\frac{4}{15}=\frac{17}{30}.
$$
所以 $L_{\text{新}}(s)=L_{\text{旧}}(s-17/30)$，方向复传递函数乘 $e^{-2\pi \mathrm i\nu(17/30)}$。这个因子模长恰为一，所以 MTF 完全不变，却不能从复传递函数里删掉相位。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 水平法线时，只有宽度 $1$ 起作用，像素部分倍数为 $|\operatorname{sinc}(1/2)|=2/\pi$，故合成 MTF 为 $8/(5\pi)$。竖直法线时用高度 $2$，倍数为 $|\operatorname{sinc}(1)|=0$，合成 MTF 为 $0$。竖直方向无法从该频率的合成值辨识任意光学 MTF；除以零不是一种校正。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 两者均是横纵两个归一化密度的乘积，积分掉纵向时都只剩同一个横向高斯，故法线水平的直边产生相同的过渡和 MTF。改用竖直法线时，边导数分别变成宽 $2$ 与宽 $4$ 的均匀密度。取 $\nu=1/4$，它们的 MTF 分别是 $|\operatorname{sinc}(1/2)|=2/\pi$ 和 $|\operatorname{sinc}(1)|=0$，可区分。这也解释了为什么看见点扩散的一份投影，不等于看见点扩散本身。

</div>

## 第十九章

[返回本章习题](19_slanted_edge_sampling_and_difference_transfer.md#习题)。

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** $qi-pj=5i-2j$，$j=0,1,2,3,4$ 给余数 $0,3,1,4,2$。合并无限列后每个整数对应一个位置，因此相邻投影间隔 $\delta=1/\sqrt{29}$；单行的相邻列间隔 $5/\sqrt{29}$。若边平行像素列，则 $p=0,q=1$，每一行的投影只是同一串间隔 $1$ 的点，增加行数可平均读数，不能提供新的相位。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 因子取 $\operatorname{sinc}(\nu/4)$。在 $\nu=0$ 倍率和倒数都为 $1$；在 $\nu=1$ 倍率为
$$
 \frac{\sin(\pi/4)}{\pi/4}=\frac{2\sqrt2}{\pi},
$$
倒数为 $\pi/(2\sqrt2)$；在 $\nu=2$ 倍率 $2/\pi$，倒数 $\pi/2$。在 $\nu=4$ 第一个 sinc 零点恰出现，连续差分平均已经把该频率消掉，不可能从它直接除回原值。并且当 $\delta=1/4$ 时样点频率为 $4$、无混叠的名义 Nyquist 边界为 $2$；即使校正倍率非零，从离散数据作连续估计仍要检查别频项。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 零频值是 $\delta\sum_{\ell=-M}^M L_\delta(x_\ell)$。相邻中点距离 $\delta$，式 (19.2) 的右端减左端逐格相消，剩下
$$
E\!\left(x_*+(M+1/2)\delta\right)
   -E\!\left(x_*-(M+1/2)\delta\right).
$$
给定端点时，零频估计为 $0.95-0.02=0.93$，少了暗端尾部 $0.02$ 与亮端尾部 $0.05$，总计 $0.07$。因为 sinc 校正的零频因子为 $1$，它不能补这项截断损失。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 从第 $\ell$ 格开始的 $m$ 个差分求平均，原始噪声逐项相消，只剩
$$
\frac1m\sum_{j=0}^{m-1} d_{\ell+j}
 =\frac{\varepsilon_{\ell+m}-\varepsilon_\ell}{m\delta}.
$$
两端独立，所以方差为 $2\sigma^2/(m^2\delta^2)$。若把差分独立，便错误得到 $2\sigma^2/(m\delta^2)$。每个内部读数同时以正号进入左差分、负号进入右差分，造成负邻接协方差并在平均中抵消；只有外端未成对。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 式 (19.7) 给位置误差至多 $40(0.002)+0.03=0.11$ 像素。绝对连续边曲线的斜率本质上界 $0.5$，乘得读数误差至多 $0.055$。虽然 $0.11<0.25/2=0.125$，分箱仍不一定不变：一个样点可本来就在分界线一侧 $0.001$ 像素处，此时朝分界线的 $0.01$ 像素误差已能使其移到相邻箱。只有知道样点离任一分界都比其误差界更远时，才能逐个保证留在原箱。

</div>

## 第二十章

[返回第二十章习题](20_bayer_mosaic_modulation_and_color_band_separation.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 按行索引 $m$、列索引 $n$ 排列，滤阵是
$$
 C=\begin{pmatrix}10&6\\6&2\end{pmatrix}.
$$
单位化变换在本题除以 $2$，所以 $\widehat C(0,0)=12$，$\widehat C(1,0)=(10+6-6-2)/2=4$，$\widehat C(0,1)=(10-6+6-2)/2=4$，而 $\widehat C(1,1)=(10-6-6+2)/2=0$。取 $K=\{(0,0)\}$，三组合在该频率的系数为 $12,4,0$，逆变换得到常数 $L=6,P=2,Q=0$。代入 (20.3) 恢复 $R=10,G=6,B=2$。两个不同位置读出同一个红蓝差，不需要把它们再相加成两倍。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 设灰度数组为 $g$。此时 $R=G=B=g$，由 (20.1) 可得 $L=g,P=Q=0$，所以无论 $g$ 是否带限，每个像素都有 $C_{mn}=g_{mn}$。限制“已知灰度”已经把每像素三个未知数变成统一的一个。仅见到滤阵，则可以同时存在彩色解释，例如在任何偶偶格把蓝通道改成 $g_{mn}+\eta$，其中 $\eta>0$，但不改该格的红通道；这仍产生相同滤阵，却不再是灰度场。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 第一轴跨度 $4<6$，第二轴跨度 $2<4$；无论用哪一个非零半圈移位，至少有一轴可以判定两带不交。$(2,7)$ 的第二坐标代表 $-1$，在 $K$ 中。模 $(12,8)$ 计算，
$$
 \xi+x=(8,7),\qquad \xi+y=(2,3),\qquad \xi+z=(8,3).
$$
故 $(\widehat L,\widehat P,\widehat Q)(\xi)=(8,2,-1)$。线性逆式可在频域逐点使用，得到 $\widehat R(\xi)=8+4-1=11$、$\widehat G(\xi)=8+1=9$、$\widehat B(\xi)=8-4-1=3$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 蓝通道仅在奇奇格有人测。因此偶偶格增加量对 $C$ 完全不可见，奇奇格增加多少，对应的滤阵读数就增加多少，二者不存在跨格相抵。具体取 $R=G=B=1$，只在一个偶偶格把 $B$ 改为 $2$。两张三通道图在该格颜色不同，但每个通道处处为正、原始滤阵处处都是 $1$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 原式的 $(-1)^m$ 变成 $-(-1)^m$，$(-1)^n$ 不动，乘积变号，即
$$
 C'_{mn}=L_{mn}+\big(-(-1)^m+(-1)^n\big)P_{mn}-(-1)^{m+n}Q_{mn}.
$$
仍假设四带不交，基带正确；$\widehat C'(\xi+x)=-\widehat P(\xi)$、$\widehat C'(\xi+y)=\widehat P(\xi)$、$\widehat C'(\xi+z)=-\widehat Q(\xi)$。误把两个 $P$ 副本同号平均甚至会把真实 $P$ 抵消，且 $Q$ 的符号也错。这里改变的是滤色掩模相位，场景本身并没有整体移动，所以不能附加一个整图平移的谱相位来解释。

</div>

## 第二十一章

[返回第二十一章习题](21_bayer_color_aliasing_noise_and_residual_diagnostics.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 记两个副本的估计误差为 $a,b$。平均值和差值的中心化量是 $(a+b)/2$、$(a-b)/2$。于是
$$
 \operatorname{Cov}_{\mathbb C}(\widetilde P_0,D)
 =\tfrac14\mathbb E[(a+b)(\bar a-\bar b)]
 =\tfrac14(v_x-v_y)
$$
，其中 $v_x,v_y$ 分别为误差方差，交叉项因不相关为零。白噪声时二者相同，故两统计量不相关；方差不同则会留下方差差的四分之一。不能在不知道分布时把不相关写成相互独立。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 对第一副本取实权 $w$，误差方差是 $4w^2+(1-w)^2=5(w-1/5)^2+4/5$。故权重为 $(1/5,4/5)$，最小方差 $4/5$。等权平均方差为 $(4+1)/4=5/4$；只用较安静的第二副本方差为 $1$。有用的不是“任何二者平均都会更好”，而是把较安静副本的权重设得更大。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 灰度棋盘在偶偶、奇奇格的三通道都是 $(6,6,6)$，在偶奇、奇偶格都是 $(4,4,4)$。常色场的每个格都为 $(6,4,6)$。按 RGGB 逐格抽样，两张滤阵都是
$$
     C=\begin{pmatrix}6&4\\4&6\end{pmatrix},
$$
并按周期重复。还原算法以相同输入得到同样输出，但两幅原图不相同，故确定性方法不可能都还原正确。对随机化方法，相同输入也给完全相同的输出分布；一个分布不能分别以概率一等于两个不同原图，故无法给出两边都正确的保证。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 灰度场有 $P=Q=0$，频率 $x$ 处的亮度系数是 $a\sqrt{MN}$，$y,z$ 处为零，基频亮度为 $\lambda\sqrt{MN}$。由 (21.2)，得到常量 $\widetilde L=\lambda,\widetilde P=a/2,\widetilde Q=0$，而半差 $D=a\sqrt{MN}/2$ 对应常量 $a/2$。颜色逆式给 $\widetilde R=\lambda+a,\widetilde G=\lambda,\widetilde B=\lambda-a$。条纹的污染仅在 $P$ 的一条副本带，因此差值有读数；对角棋盘的高频只进入 $Q$ 带，两个 $P$ 副本仍一致，差值不响。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 三个组合分别从 $K$、$(K+x)\cup(K+y)$、$K+z$ 中的噪声线性求和，所用频率彼此不交。噪声谱的 Hermitian 协方差在不同频率间为零，故任一像素上三组逆变换结果也互不相关；因 $K=-K$，这些结果为实。由推论 21.4，三者方差顺序为 $(v,v/2,v)$。用 (20.3) 合成，逐项平方系数得到
$$
 \operatorname{Var}(\widetilde R)=v+4(v/2)+v=4v,\qquad
 \operatorname{Var}(\widetilde G)=v+v=2v,\qquad
 \operatorname{Var}(\widetilde B)=v+4(v/2)+v=4v .
$$
这是理想白噪声、带限、周期格下的传播结果，不能代替实际不同滤色通道的异方差模型。

</div>

## 第二十二章　像素重叠积分、守恒重采样与复合损失

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

源长度为 $(2,3)$，目标长度为 $(1,3,1)$。直接求区间交集有

$$
W=\begin{pmatrix}1&0\\1&2\\0&1\end{pmatrix},\quad
R=\begin{pmatrix}1&0\\1/3&2/3\\0&1\end{pmatrix}.
$$

所以 $Ru=(2,6,8)$。源总积分 $2\cdot2+3\cdot8=28$；目标总积分 $1\cdot2+3\cdot6+1\cdot8=28$。误用不加权求和则得到 $10$ 和 $16$，它们不是总通量。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

源平方范数为 $2\cdot4+3\cdot64=200$，目标为 $4+3\cdot36+64=176$，损失 $24$。只有中间目标像素混合了两种亮度：其平均值为 $6$，在其中旧像素值 $2$ 的重叠长度是 $1$，值 $8$ 的长度是 $2$，故平方损失

$$
1(2-6)^2+2(8-6)^2=16+8=24.
$$

首尾各只含一个源值，偏差均为零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

此时源长度均为 $1$，目标长度为 $(1/2,1,1/2)$，故

$$
R=\begin{pmatrix}1&0\\1/2&1/2\\0&1\end{pmatrix},
\qquad S=\begin{pmatrix}1/2&1/2&0\\0&1/2&1/2\end{pmatrix},
\qquad T=\begin{pmatrix}3/4&1/4\\1/4&3/4\end{pmatrix}.
$$

本征向量 $(1,1)$、$(1,-1)$ 的本征值分别为 $1,1/2$。将初值分解为 $(1,1)-(1,-1)$，往返 $r$ 次得到 $(1-2^{-r},1+2^{-r})$，总积分不变，反差逐次减半。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

源协方差 $C=\operatorname{diag}(4,9)$，所以

$$
RCR^\mathsf T=
\begin{pmatrix}
4&2&0\\
2&13/4&9/2\\
0&9/2&9
\end{pmatrix}.
$$

目标通量为 $v_1/2+v_2+v_3/2$，实际上恰等于 $u_1+u_2$。直接按协方差计算其方差，

$$
4/4+13/4+9/4+2(1/2)2+2(1/2)(9/2)=13,
$$

与源总通量方差 $4+9=13$ 一致。如果把新读数误当独立，会漏掉交叉项。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

两个轴均使用第三题的 $R$，故

$$
V=RUR^\mathsf T=
\begin{pmatrix}
1&2&3\\
3&4&5\\
5&6&7
\end{pmatrix}.
$$

纵横面积权重向量都是 $(1/2,1,1/2)$。新图三行按横向长度加权的和为 $(4,8,12)$，再按纵向长度求和为 $2+8+6=16$，等于源值总和。按横向加权的平方和分别为

$$
\tfrac12+4+\tfrac92=9,\qquad
\tfrac92+16+\tfrac{25}2=33,\qquad
\tfrac{25}2+36+\tfrac{49}2=73.
$$

故面积加权平方范数为 $9/2+33+73/2=74$；源为 $1+9+25+49=84$，损失 $10$。

</div>

## 第二十三章　像素内部的分片线性重建与精确再积分

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

源中心为 $1/2,2,7/2$，两侧中心距都是 $3/2$，所以

$$
d_2^-=(4-1)/(3/2)=2,\quad d_2^+=(7-4)/(3/2)=2.
$$

斜率为 $(0,2,0)$，中间重建 $q(x)=4+2(x-2)$。两半区间中心是 $3/2,5/2$，平均值分别为 $3,5$，新积分 $3+5=8$ 与原中间像素积分 $2\cdot4=8$ 一致。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

内点两侧差分是 $7,-5$，异号，故 minmod 给零，三段斜率均为零。重建最大亮度为 $9$。若取 $s_2=8$，则中心 $3/2$ 处亮度仍为 $9$，左右端点亮度分别为 $9-4=5$ 和 $9+4=13$。平均值仍为 $9$，却产生了比全部旧亮度更大的值 $13$。平均值守恒与无新极值是两个不同约束。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

源中心为 $1/2,3/2,5/2,7/2$，平均值为 $(2,4,6,8)$，内点斜率均为 $2$。这里 $J$ 两半恰好分别取第二、第三个源像素的一半，所以常数重建平均为 $(4+6)/2=5$。线性重建在两个内点像素完全等于 $2x+1$，真实目标平均为 $2\cdot2+1=5$，因此两种重建在这个特定对称区间恰好都正确。

而 $J'=[0,1/2]$ 位于首像素内，常数与指定的线性重建都给 $2$；真实平均为 $2\cdot(1/4)+1=3/2$。误差 $1/2$ 源于边界设定，而非线性积分公式。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

中间斜率为 $2$，三段重建分别为 $1$、$2x$、$5$。目标平均值逐段计算：

$$
\begin{aligned}
v_1&=1,\\
v_2&=\frac{(1/4)\cdot1+\int_1^{5/4}2x\,dx}{1/2}
=\frac{1/4+9/16}{1/2}=\frac{13}8,\\
v_3&=\int_{5/4}^2 2x\,dx+(1/4)\cdot5
=4-\frac{25}{16}+\frac54=\frac{59}{16},\\
v_4&=5.
\end{aligned}
$$

四个值非减。目标长度为 $(3/4,1/2,1,3/4)$，加权积分

$$
\frac34+\frac{13}{16}+\frac{59}{16}+\frac{15}4
=9,
$$

等于源积分 $1+3+5=9$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

原平均为 $(1/3,7/3,19/3)$，两侧差分分别为 $2,4$，故中间斜率取 $2$，重建为

$$
q(x)=\frac73+2(x-\tfrac32)=2x-\frac23.
$$

子区间 $[1,3/2]$ 的真实平均亮度为

$$
2\int_1^{3/2}x^2\,dx
=\frac{2}{3}\left(\frac{27}8-1\right)=\frac{19}{12}.
$$

常数重建给 $7/3=28/12$，误差 $9/12$；线性平均取中点 $5/4$，值 $5/2-2/3=11/6=22/12$，误差 $3/12$，在这次比较中有所改善。整体误差界取 $H=1,L=3,A=6,B=2$，故 $\int_0^3|q-f|\le(6+12)\cdot1=18$。这是全局保守上界，而不是该具体误差的精确值。

</div>

## 第二十四章

[返回第二十四章习题](24_polygon_overlap_moments_and_conservative_affine_pixels.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1 解。** 四个 $D_i$ 依次为 $0,2,2,0$，故面积为二。只有中间两条边贡献一阶矩，它们的端点向量和分别为 $(4,1)$、$(2,2)$；乘各自的二再除六，得到 $m=(2,1)$，所以中心为 $(1,1/2)$。反转顺序交换每条边两个端点，端点和不变而叉积反号，两个有符号总量都反号；真实面积和真实一阶矩须统一改回。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2 解。** 三条边分别给 $D_i=-2,5,-1$，有符号和为二，面积为一。向量和按 (24.2) 为
$$
 \frac{-2(4,2)+5(4,3)-(2,3)}{6}=(5/3,4/3).
$$
因面积为一，这就是中心。原点在三角形外时，从原点扫过某条边对应的有向面积可以为负；散度公式要求整体按方向相加，逐项取绝对值会把正确的抵消变成重复计入。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3 解。** 用公共边 $x_1=1$ 将菱形切成两个等面积三角形，每个面积 $1/4$，中心分别为 $(5/6,1/2)$、$(7/6,1/2)$。常数重建平均是 $(2+4)/2=3$。两只旧像素的中心分别为 $(1/2,1/2)$、$(3/2,1/2)$，所以在两个三角中心的亮度分别为 $2+1/3$、$4+1/3$。仿射积分的目标平均是二者的平均 $10/3$。纵向偏移都为零，不是因为纵向斜率为零，而是这次切片的中心高度没有改变。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4 解。** 原斜率到四角的最大抬高与最大降低均为 $(2+1)/2=1.5$。允许向上、向下都偏离 $0.3$，故 $\theta=0.3/1.5=1/5$，最终斜率为 $(1/5,1/5)$。中心化线性项在矩形上的积分仍为零，不管乘什么系数；因此面积二乘平均 $0.4$，整只像素的通量仍为 $0.8$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5 解。** 令 $q$ 在各旧像素上等于其 $q_i$，于是 $\sum_j|J_j|v_j=\int_U q(x)\,dx$。整图旧通量是 $\int_\Omega q$，两者相差 $\int_{\Omega\setminus U}q$。只在 $U$ 上做再积分没有凭空丢掉 $U$ 内的通量；去掉 $\Omega\setminus U$ 是另一个操作。如果被裁区域通量未知，不能据输出和证明全图守恒，即使碰巧通量为零也不是一般保证。

</div>

## 第二十五章

[返回第二十五章习题](25_fractional_pixel_translation_and_accumulated_blur.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1 解。** 三次半格的核在偏移 $0,1,2,3$ 上依次为 $(1,3,3,1)/8$，均值 $3/2$、方差 $3/4$。一次总移动 $3/2$ 格的核只在 $1,2$ 两处取 $1/2$，均值同为 $3/2$，方差 $1/4$。两者的位置一样，但前三次各自混合累积的方差更大。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2 解。** 对偏移 $J$，输出为
$$
 \mathbb E[(j+J)^2]=(j+\mathbb E J)^2+\operatorname{Var}J.
$$
所以两核若有同一均值，前一项相消，结果之差只是各自方差之差，与 $j$ 无关。用这排不受求和限制的测试序列，可以精确看见“相同总位置但不同平均宽度”的效果。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3 解。** 负偏移相当于偏移 $-1$ 的概率为 $\theta$、偏移零的概率为 $1-\theta$。与正偏移相叠，得到偏移 $-1,0,1$ 的权重
$$
   \theta(1-\theta),\quad (1-\theta)^2+\theta^2,\quad\theta(1-\theta).
$$
均值为零，中心方差为 $2\theta(1-\theta)h^2$。在 $\xi=\pi$，两个偏移一格的项各给因子 $-1$，故振幅乘子为 $(1-2\theta)^2$。一般不是一；$\theta=1/2$ 时条纹被完全消掉，逆移再也带不回来。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4 解。** 两方向各自叠四次，均值为 $(2h,h)$。横向方差 $4(1/2)(1/2)h^2=h^2$，纵向为 $4(1/4)(3/4)h^2=3h^2/4$。由于每步核是两个方向的权重乘积，轴偏移独立，非对角协方差为零。一步移动 $(2h,h)$ 是整格置换，中心协方差为零矩阵。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5 解。** 分两步时，偏移核在 $0,1,2$ 的权重为 $1/3,1/2,1/6$，平均 $5/6$。按独立和的方差，结果为 $(1/3)(2/3)+(1/2)(1/2)=17/36$，单位 $h^2$。一步走完只在 $0,1$，权重为 $1/6,5/6$，得到 $5/36$，比两步少 $1/3$。每步以先前混合结果为输入，因此各路径的权重要相乘再按总偏移合并；直接相加不会得到正规化的正确合成核。

</div>

## 第二十六章

[返回第二十六章](26_gaussian_two_point_sources_and_spatial_mode_information.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

两个密度与 $g_\sigma(y)$ 的比分别为 $e^{-d^2/(8\sigma^2)}e^{yd/(2\sigma^2)}$ 和 $e^{-d^2/(8\sigma^2)}e^{-yd/(2\sigma^2)}$。等权平均得到双曲余弦，对 $d$ 为偶函数。若 $v=d^2>0$，有 $\partial_v\log p=(2d)^{-1}\partial_d\log p$，故
$$
 \mathcal I_v=\frac{\mathcal I_{\rm dir}(d)}{4d^2}
       \longrightarrow \frac1{32\sigma^4}.
$$
两种参数在零点处不是具有非零导数的正则换元，因此一个信息有正极限、另一个趋零并不矛盾。在正参数范围内它们仍由链式法则严格相连。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

取 $z=y/(\sqrt2\sigma),t=s/(2\sqrt2\sigma)$。生成式的前三项是 $1+2zt+(4z^2-2)t^2/2$。换成归一基后，振幅系数分别为
$$
 e^{-s^2/(8\sigma^2)}
       \left(1,\ \frac{s}{2\sigma},\
                \frac{(s/(2\sigma))^2}{\sqrt2}\right).
$$
令 $\lambda=s^2/(4\sigma^2)$，平方给 $e^{-\lambda}(1,\lambda,\lambda^2/2)$。$s$ 取反会改奇数模态振幅的符号、保留偶数模态；单独记录各正交模态的概率只看平方模，不能读取这个符号。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

用两类 Fisher 公式相除，
$$
 \frac{\mathcal I_{\rm bin}}{\mathcal I_{\rm mode}}
      =\frac{\lambda}{e^\lambda-1}
      =1-\frac{\lambda}{2}+O(\lambda^2).
$$
双源时漏判就是 $N$ 次独立试验都给 $J=0$，概率为 $e^{-N\lambda}$。它等于 $e^{-1}$ 当且仅当 $N\lambda=1$，即 $d=4\sigma/\sqrt N$。在理想单源、中点已知且背景为零的假设里，这条规则不会报出非零模态；引入背景后不再如此。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

由 $Y=Z\pm d/2$，$\mathbb EY^2=\sigma^2+d^2/4$，故 $\widehat{d^2}=4(\overline{Y^2}-\sigma^2)$ 无偏。四阶矩为 $3\sigma^4+(3/2)\sigma^2d^2+d^4/16$，所以
$$
 \operatorname{Var}(\widehat{d^2})
    =\frac{16}{N}(2\sigma^4+\sigma^2 d^2).
$$
小间距时，平方间距的标准差是 $O(\sigma^2/\sqrt N)$；令真实 $d^2$ 与这项同一量级，相应 $d$ 的量级为 $\sigma N^{-1/4}$。估计值可能小于零，直接开平方会引入额外边界处理；此处只比较无偏平方量的波动，没有证明所有直接成像估计器都达不到某个下界。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

对任一输出，记两条件概率为 $p_+,p_-$。加权 Cauchy–Schwarz 给
$$
 \frac{[\theta p_+'+(1-\theta)p_-']^2}{\theta p_++(1-\theta)p_-}
 \le \theta\frac{(p_+')^2}{p_+}
      +(1-\theta)\frac{(p_-')^2}{p_-}.
$$
零概率按各自支持上的信息处理，或先对非零项应用不等式再取极限。对输出求和即得标签遗忘不增信息。每个条件的光学上界仍为 $1/(4\sigma^2)$，因为两源位移对 $d$ 的导数大小仍是 $1/2$。Hermite–Gaussian 测量在 $s=\pm d/2$ 的模态概率恰相同，所以不管固定混合权是哪一个，这个输出仍是均值 $d^2/(16\sigma^2)$ 的 Poisson 分布，达到同一上界。这里固定的是两源几何中点，并不是未知的不等亮度光学质心。

</div>

## 第二十七章

[返回第二十七章](27_mode_misalignment_crossover_and_two_reference_identifiability.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

第一组两位移是 $3,1$，均值 $\{9/4,1/4\}$；第二组两位移是 $3,-1$，Poisson 均值仍为 $\{9/4,1/4\}$。标签等权，完整分布确实一致。反射给例如 $(c,d)=(-2,2)$，两位移变为 $-1,-3$，计数也相同。三组参数的光学振幅不必相同，无法分辨特指当前的单基准模态编号测量。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

两参考给 $4\sigma^2\mu_1=(c+h)^2+d^2/4$、$4\sigma^2\mu_2=(c-h)^2+d^2/4$，故
$$
 c=\frac{\sigma^2}{h}(\mu_1-\mu_2),\qquad
 d^2=8\sigma^2(\mu_1+\mu_2)-4(c^2+h^2).
$$
每批若有 $N$ 个独立光子，且两批相互独立，$\widehat c=(\sigma^2/h)(\bar J_1-\bar J_2)$ 的方差是
$$
 \operatorname{Var}(\widehat c)=
  \frac{\sigma^4}{Nh^2}\big[\operatorname{Var}J_1+\operatorname{Var}J_2\big],
 \qquad
 \operatorname{Var}J_j=\mu_j+\frac{(c-b_j)^2d^2}{16\sigma^4}.
$$
两组模态计数本身的方差随 $h$ 变化，尤其在理想全模态模型中大 $h$ 时方差和为 $O(h^2)$，不能只看式外的 $h^{-2}$ 就说精度无限提高。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

写 $T=J-\lambda$，则 $C_1=T,\ C_2=T^2-T-\lambda$。从 Poisson 的中心矩母函数 $\mathbb E e^{zT}=\exp[\lambda(e^z-1-z)]$ 求得 $\mathbb ET=0$、$\mathbb ET^2=\mathbb ET^3=\lambda$、$\mathbb ET^4=3\lambda^2+\lambda$。于是
$$
 \mathbb EC_1^2=\lambda,\quad
 \mathbb EC_1C_2=\lambda-\lambda=0,\quad
 \mathbb EC_2^2=2\lambda^2 .
$$
两正交项的平方加权分别给 $(\lambda'')^2/\lambda$、$2(\lambda')^4/\lambda^2$。将 $\lambda'=\Delta/(2\sigma^2),\lambda''=1/(2\sigma^2)$ 代入，并乘 $d^2/16$，得到 (27.3) 所列系数。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

三个相对比例 $1/(1+4\gamma^2)$ 分别是 $1,1/2,1/5$。在 $\gamma=1/2$ 时，一源的位移恰为零，另一源的位移为 $d$，所以非零模态的领先概率为 $d^2/(8\sigma^2)$。但在对 $d$ 求偏导时偏移 $\Delta$ 固定，两源位置分别以 $\pm1/2$ 变化，而不是一源永远停在参考点。非零概率的领先偏导仍为 $d/(8\sigma^2)$，与精确对准相同；概率变为原来的两倍，Fisher 商 $(p')^2/p$ 就减半。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

$p_1=\mu+O(d^4)$，$\nabla_{\Delta,d}p_1=\nabla\mu+O(d^3)$，其中 $\nabla\mu=(\Delta/(2\sigma^2),d/(8\sigma^2))^T$。$n=0$ 的信息项为 $O(d^2)$；对 $n\ge2$，对任一坐标方向用 (27.4) 证明中的带标签尾界，对 $\Delta$ 时只把 $\lambda'^2=\lambda/(4\sigma^2)$ 换为 $\lambda/\sigma^2$，所以每个对角项仍是 $O(d^2)$，非对角项由 Cauchy–Schwarz 也受同阶控制。只有 $n=1$ 的矩阵 $\nabla\mu\nabla\mu^T/\mu$ 留下主项：
$$
 \lim\mathcal I_{\Delta,d}
 =\frac{1}{\sigma^2(\gamma^2+1/4)}
    \begin{pmatrix}\gamma^2&\gamma/4\\ \gamma/4&1/16\end{pmatrix}.
$$
其秩为一。当 $\gamma\ne0$，偏移方向的领先信息为正，但它和间距方向的领先得分共线；Schur 补 $I_{dd}-I_{d\Delta}^2/I_{\Delta\Delta}$ 的极限为零。此结论并不否定有限非零间距下更高阶数据可能携带额外信息，也不适用于不加条件地把 $\gamma=0$ 的零偏移导数当成可消去的正当干扰参数。

</div>
