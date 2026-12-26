# 习题解答

## 第一章

[返回本章习题](01_ore_extensions_and_left_normal_form.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 当 $n=1$ 时右边只有 $\delta(r)$。若公式对 $n$ 成立，则
$$
\delta(r^{n+1})
 =\sigma(r^n)\delta(r)+\delta(r^n)r
 =\sigma(r)^n\delta(r)+\sum_{j=0}^{n-1}\sigma(r)^j\delta(r)r^{n-j}.
$$
首项正好补上指标 $j=n$ 的一项。整个归纳保留了各因子的次序。$n=0$ 时右边是空和 $0$，左边是 $\delta(1)=0$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 将 (1.2) 分别用到 $\sigma(r)$ 与 $\delta(r)$ 上，
$$
\begin{aligned}
x^2r
 &=x\bigl(\sigma(r)x+\delta(r)\bigr)\\
 &=\bigl(\sigma^2(r)x+\delta(\sigma(r))\bigr)x
     +\sigma(\delta(r))x+\delta^2(r)\\
 &=\sigma^2(r)x^2
   +\bigl(\delta(\sigma(r))+\sigma(\delta(r))\bigr)x+\delta^2(r).
\end{aligned}
$$
这就是左正形，三个系数依次如最后一行所列。两种复合都来自实际的移位步骤。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** $\delta$ 为加法映射，并且
$$
\begin{aligned}
\sigma(r)\delta(s)+\delta(r)s
 &=\sigma(r)us-\sigma(r)\sigma(s)u
   +urs-\sigma(r)us\\
 &=urs-\sigma(rs)u=\delta(rs).
\end{aligned}
$$
在 $A=R[x;\sigma,\delta]$ 中，$(x-u)r=\sigma(r)x+\delta(r)-ur=\sigma(r)(x-u)$，所以有固定 $R$ 并把 $z$ 送到 $x-u$ 的同态 $R[z;\sigma,0]\to A$。在 $R[z;\sigma,0]$ 中，$(z+u)r=\sigma(r)(z+u)+\delta(r)$，所以有固定 $R$ 并把 $x$ 送到 $z+u$ 的同态 $A\to R[z;\sigma,0]$。两个复合分别固定系数和各自的变量，故都是恒等。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 由 $xt=(t+1)x$，
$$
(x+t)(tx+1)=(t+1)x^2+(1+t^2)x+t.
$$
在算子模型中，先以 $M_t T+I$ 作用于 $h$，得到 $t h(t+1)+h(t)$。再以 $T+M_t$ 作用，得到
$$
(t+1)h(t+2)+h(t+1)+t^2h(t+1)+t h(t).
$$
三个移位次数 $2,1,0$ 的系数分别为 $t+1,1+t^2,t$，与左正形逐项一致。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由乘积求导，$D M_t=M_t D+I$。若 $D^i M_t-M_t D^i=iD^{i-1}$，则
$$
D^{i+1}M_t
 =D(M_t D^i+iD^{i-1})
 =M_tD^{i+1}+(i+1)D^i.
$$
设非零左正形 $\sum_{i=0}^m a_i x^i$ 在算子模型中为零，且 $a_m\ne0$。对像 $\sum_i M_{a_i}D^i$ 反复使用算子映射 $U\mapsto U M_t-M_t U$。每个 $M_{a_i}$ 与 $M_t$ 交换，所以每次操作将 $D^i$ 改为 $iD^{i-1}$，并把常数乘法算子送到零。作 $m$ 次后只剩 $m! M_{a_m}$，仍应为零。将其作用到 $1$，得到 $m!a_m=0$，与特征零和 $a_m\ne0$ 矛盾。若 $m=0$，零次操作就给出这个矛盾。因此该同态单射。

特征 $p$ 时，$D^p$ 杀掉次数小于 $p$ 的单项式。对其它单项式，它的系数是 $p$ 个连续整数的乘积，在 $k$ 中为零。故 $D^p=0$，而左正形唯一性保证环中的 $x^p\ne0$。

</div>

## 第二章

[返回本章习题](02_division_algorithms_and_ore_conditions.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 商放左边，设 $q_L=a x+b$。展开得
$$
(a x+b)(t x+1)=a(t+1)x^2+(a+b t)x+b.
$$
系数比较要求 $a=(t+1)^{-1}$、$b=-1/(t(t+1))$，余数为 $r_L=-b=1/(t(t+1))$。商放右边，设 $q_R=c x+d$。由移位规则，
$$
(t x+1)(c x+d)=t\sigma(c)x^2+\bigl(t\sigma(d)+c\bigr)x+d.
$$
故 $c=\sigma^{-1}(1/t)=1/(t-1)$，$d=\sigma^{-1}(-c/t)=-1/((t-1)(t-2))$，相应余数为 $r_R=-d=1/((t-1)(t-2))$。两种余数都是次数零的非零元素，所以满足各自的次数约束。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 由 $x t^2=t^2 x+2t$，再左乘一次 $x$ 得
$$
x^2 t^2=t^2 x^2+4t x+2.
$$
将 $t^2x^2$ 解出，再代入 $t x=x t-1$，得到
$$
t^2 x^2=x^2t^2-4t x-2=x^2t^2-4x t+2.
$$
末式的右系数按次数二、一次、零次分别为 $t^2,-4t,2$，由定理 2.3 证明中得到的右基唯一确定。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 找共同右倍式时设
$$
x(x+a)=(x+t)(x+b).
$$
左边是 $x^2+a x+a'$，右边是 $x^2+(b+t)x+b'+t b$，其中撇号为 $d/dt$。一次系数给 $a=b+t$，常数系数继而给 $1=t b$。故
$$
x(x+t+t^{-1})=(x+t)(x+t^{-1}).
$$
找共同左倍式时设 $(x+a)x=(x+b)(x+t)$。右边是 $x^2+(t+b)x+1+b t$，左边常数为零，故 $b=-t^{-1}$、$a=t-t^{-1}$，得到
$$
(x+t-t^{-1})x=(x-t^{-1})(x+t).
$$
两式都是次数二的非零多项式，分别给出所求两种共同倍式。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** $\delta=0$ 时，$x^m a=\sigma^m(a)x^m$。因此 $x^m A$ 从次数 $m$ 起的系数都属于 $\sigma^m(D)=\mathbb Q(t^{2^m})$，而 $(t x^m)A$ 的相应系数属于 $t\sigma^m(D)$。若两边有相等的非零系数，相除可得 $t\in\sigma^m(D)\subseteq\sigma(D)$，与 §2.4 相矛盾。因此交只有零。

若 $t^2x^m=x^m q$，次数公式要求 $q$ 是常数，系数比较给 $t^2=\sigma^m(q)$。当 $m=1$，可取 $q=t$。对于 $m\ge2$，记 $d=2^m$。任意非零 $\mathbb Q(t^d)$ 元素可写成 $P(t^d)/Q(t^d)$，其中 $P,Q$ 为非零有理系数多项式。分别提出 $P,Q$ 的自变量的最大幂次因子，得此比值在 $t=0$ 的阶为 $d$ 的整数倍。$t^2$ 的阶为 $2$，而 $d\ge4$，故 $t^2$ 不在像中。所求仅有 $m=1$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 设 $I$ 是非零左理想，在 $I$ 中选择次数最小的非零元素 $g$。对任何 $f\in I$，用 (2.2) 写成 $f=q_Lg+r_L$，则 $r_L=f-q_Lg$ 也在 $I$。其次数小于 $\deg g$，故只能为零。因此 $I\subseteq Ag$；反向包含来自 $g\in I$。若 $\sigma$ 为自同构，取非零右理想 $J$ 的最低次数非零元素 $g$，用 (2.3) 得 $r_R=f-g q_R\in J$，同理 $J=gA$。

求导环内 $xt$ 属于 $xA$，而其左正形 $tx+1$ 有非零常数项。$Ax$ 中各左正形的常数项都为零，因此 $xt\notin Ax$。反过来，$tx\in Ax$。若 $tx=xq$，由次数公式 $q$ 必为常数 $c$，最高系数给 $c=t$，可 $xt=tx+1$，矛盾。故这次 $tx\notin xA$。

</div>

## 第三章

[返回本章习题](03_ore_fraction_division_rings.md#习题)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 若 (3.1) 成立，$su=tv$、$au=bv$ 给出
$$
at u=t(au)=b t v=b s u.
$$
消去右端的非零因子 $u$ 得 $at=bs$。反过来，若 $at=bs$，取 $u=t,v=s$，交换性给 $su=tv$，分子相等也满足 (3.1)。这一选择在 (3.2) 给出 $(at+bs)(st)^{-1}$。在 (3.3) 中，取 $v=s,u=b$ 得 $bv=su$，乘积是 $(ab)(ts)^{-1}=(ab)(st)^{-1}$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 练习 2.3 给出 $u=x+t+t^{-1}$、$v=x+t^{-1}$。展开 $xu$ 得 $x^2+(t+t^{-1})x+1-t^{-2}$，其中用到 $xt^{-1}=t^{-1}x-t^{-2}$。另一方面，
$$
(x+t)v=x^2+xt^{-1}+tx+1=x^2+(t+t^{-1})x+1-t^{-2}.
$$
因此 $xu=(x+t)v$ 是非零共同右倍式。两份原分式的分子都是 $1$，用 (3.2) 得
$$
x^{-1}+(x+t)^{-1}=(2x+t+2t^{-1})\bigl(x(x+t+t^{-1})\bigr)^{-1}.
$$

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 将第一个分式写成 $1x^{-1}$，第二个写为 $t1^{-1}$。在 (3.3) 取 $v=x^2,u=t x-1$，因为
$$
x(t x-1)=(t x+1)x-x=t x^2.
$$
于是 $x^{-1}t=(t x-1)(x^2)^{-1}=t x^{-1}-(x^2)^{-1}$，所求差为 $-(x^2)^{-1}$。$x^2$ 在整环中非零，所以这里的差也非零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 置 $y=x+1$。对任意 $r\in\mathbb Q(t)$，$(x+1)r=r(x+1)+r'$。由定理 1.2，固定系数且 $x\mapsto x+1$ 给出环同态。同样 $x\mapsto x-1$ 给出另一同态，两个复合固定系数和 $x$，所以这两者互逆。将这两个自同构分别与 $A\hookrightarrow Q_r(A)$ 复合，都会把非零元素送到单位。定理 3.1 给出唯一延拓，延拓的复合由同一唯一性互为逆。

$t x^{-1}$ 的像为 $t y^{-1}$。由 $yt=ty+1$，得 $y^2 t=t y^2+2y$，故 $y^2(t y^{-1})=t y+2$。因此所求的左分式为 $(y^2)^{-1}(t y+2)$，其中左分母确为 $(x+1)^2$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 取 $s,b\in A\setminus\{0\}$。$s^{-1}$ 和 $b$ 都在给定的右分式集合中。由乘法封闭性，$s^{-1}b=c u^{-1}$，其中 $c\in A,u\in A\setminus\{0\}$。在 $K$ 中左乘 $s$、右乘 $u$，有 $b u=s c$。这等式的两边都在 $A$，由嵌入性可在 $A$ 中成立，而且 $bu\ne0$。若 $b=0$，直接取 $u=1,c=0$。这就是右 Ore 条件。第二章 §2.4 已算出那里的 $xA\cap txA$ 只有零，故该环无法在任意一个包含它的除环里使全体单右分母元素在乘法下封闭。

</div>
