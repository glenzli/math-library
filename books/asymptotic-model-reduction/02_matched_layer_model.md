# 第二章　内层和外层近似怎样在同一方程接合

把一根长度为 $1$ 的细杆两端都固定在零温度，杆身则与沿途的环境交换热量。若不考虑沿杆传热，每一小段都会与所在处的环境达到平衡。假设这样算出的温度是 $1+x^2$，其中 $x$ 是从左往右的位置。这个答案在中段很自然，却在两端分别给出 $1$ 和 $2$。前一章问删去一项后哪个初值还能留下；这里条件分居两端，删项后甚至没有积分常数可以调节。沿杆传热再弱，也不能把端点的温度改掉。能不能只在两端附近修正局部平衡，又不破坏中段已经算对的部分？判断接得好不好，不能只看几处温度是否对得上，还要看整段上最坏能差多少。

## 2.1 删项以后，哪里还算得准

**例 2.1（两端固定的温度）。** 设 $\varepsilon>0$，记 $f(x)=1+x^2$，$L_\varepsilon w=-\varepsilon w''+w$。在 $C^2([0,1])$ 中求实值函数 $u_\varepsilon$，使
$$
L_\varepsilon u_\varepsilon=f \quad (0<x<1),
\qquad u_\varepsilon(0)=u_\varepsilon(1)=0.
\tag{2.1}
$$

删掉二阶项，只剩代数方程 $u_0=f$。这里的下标 $0$ 表示外解，不表示原边值问题在 $\varepsilon=0$ 时有解。因为在开区间上取值为 $f$ 的函数若在闭区间上连续，两端就只能取 $1$ 和 $2$。不过，端值不对并不意味着中段也不对。要分清这两件事，先把原问题解出来。

**解。** 因为 $f''=2$，所以 $p_\varepsilon=f+2\varepsilon$ 满足 $L_\varepsilon p_\varepsilon=f$。记 $\delta=\sqrt{\varepsilon}$。齐次方程 $L_\varepsilon w=0$ 的特征根是 $\pm 1/\delta$，通解由两个相应的指数函数张成。为了直接读出端值，改用这组基底：
$$
S_L(x)=\frac{\sinh((1-x)/\delta)}{\sinh(1/\delta)},
\qquad
S_R(x)=\frac{\sinh(x/\delta)}{\sinh(1/\delta)}.
\tag{2.2}
$$
两者都解齐次方程。$S_L$ 在左端为 $1$、右端为 $0$，$S_R$ 则相反，所以它们线性无关，且各自的系数就是齐次修正的相应端值。于是对每个 $\varepsilon>0$，式（2.1）有唯一解
$$
u_\varepsilon(x)=f(x)+2\varepsilon
 -(1+2\varepsilon)S_L(x)-(2+2\varepsilon)S_R(x).
\tag{2.3}
$$

这个式子把内部平衡与端点修正分开了。端点的影响能传多远？把双曲正弦写成指数，可得
$$
S_L(x)=e^{-x/\delta}
 \frac{1-e^{-2(1-x)/\delta}}{1-e^{-2/\delta}},
\qquad 0\le S_L(x)\le e^{-x/\delta}.
\tag{2.4}
$$
在 $[0,1]$ 上，分式的分母为正，分子非负且不超过分母。由 $S_R(x)=S_L(1-x)$，也有 $0\le S_R(x)\le e^{-(1-x)/\delta}$。

**定义 2.1（均匀误差）。** 对实值连续函数 $w$，记 $\|w\|_\infty=\max_{x\in[0,1]}|w(x)|$。若 $v_\varepsilon$ 是 $u_\varepsilon$ 的连续近似式，其在全区间的均匀误差为 $E_\varepsilon(v_\varepsilon)=\|u_\varepsilon-v_\varepsilon\|_\infty$。若这个误差在 $\varepsilon\to0^+$ 时趋于零，就说 $v_\varepsilon$ 在 $[0,1]$ 上均匀逼近 $u_\varepsilon$。

对任意固定的 $0<a\le 1/2$，由式（2.3）和（2.4），
$$
\max_{a\le x\le 1-a}|u_\varepsilon(x)-u_0(x)|
 \le 2\varepsilon+(3+4\varepsilon)e^{-a/\delta}
 \longrightarrow 0.
\tag{2.5}
$$
但若不许去掉端点，仅在 $x=1$ 就有 $|u_\varepsilon(1)-u_0(1)|=2$，所以外解并不均匀。把位置固定再令 $\varepsilon\to0^+$，能看见中段的局部平衡和端点的零温度，却看不见两者之间的过渡。要看见这段过渡，观察点得随参数一起移动。

## 2.2 换一把尺，再找共同的值

先看左端。若用 $x=\ell X$ 放大端点附近，令 $W(X)=u_\varepsilon(\ell X)$，链式法则给出
$$
-\frac{\varepsilon}{\ell^2}W''(X)+W(X)=f(\ell X).
$$
端点处要补回的温度差是 $1$，不会随 $\varepsilon$ 变小。要让二阶项仍能在这个窗口里和 $W$ 抗衡，可以取 $\ell=\delta=\sqrt{\varepsilon}$。这也正是式（2.4）中指数衰减所用的长度。右端用向内量的距离 $Y=(1-x)/\delta$；坐标方向反过来，但二阶导数不变号。

在固定的 $X$ 窗口内，$f(\delta X)$ 趋于 $1$；在固定的 $Y$ 窗口内，$f(1-\delta Y)$ 趋于 $2$。先用这两个常数构造首项内解。它们各满足近处的端值，远处则应接到外解靠近该端时的值，而不是接到另一个物理端点的零温度。因此在半直线上求
$$
\begin{aligned}
-U_L''+U_L&=1, & U_L(0)&=0, & \lim_{X\to\infty}U_L(X)&=1,\\
-U_R''+U_R&=2, & U_R(0)&=0, & \lim_{Y\to\infty}U_R(Y)&=2.
\end{aligned}
$$
例如左端的通解是 $1+A e^{-X}+B e^X$。远处的条件排除增长项，近处的条件给出 $A=-1$。右端同样排除增长项，由端值把衰减项的系数定为 $-2$。于是 $U_L(X)=1-e^{-X}$，$U_R(Y)=2(1-e^{-Y})$。

半直线上的远处，在原区间上究竟是哪里？以左端为例，可以取任意一族满足 $x_\varepsilon\to0$ 且 $x_\varepsilon/\delta\to\infty$ 的点，例如 $x_\varepsilon=\varepsilon^{1/4}$。它们离左端的距离趋于零，却已经走过越来越多个内层尺度。沿这些点，$u_0(x_\varepsilon)$ 和 $U_L(x_\varepsilon/\delta)$ 都趋于 $1$。由式（2.3）和（2.4），两个端点修正也都趋于零，所以确解同样趋于 $1$。右端取 $1-x_\varepsilon\to0$ 且 $(1-x_\varepsilon)/\delta\to\infty$，两个指数修正仍都趋于零，共同的值改为 $2$。这就是两种近似的重叠处，不需要指定一条分界线。

既然外解已经含有这些共同值，就只加上内解偏离共同值的部分。这样得到在整段上使用的**复合近似**
$$
\begin{aligned}
v_\varepsilon(x)
 &=u_0(x)+\bigl[U_L(x/\delta)-1\bigr]
             +\bigl[U_R((1-x)/\delta)-2\bigr]\\
 &=1+x^2-e^{-x/\delta}-2e^{-(1-x)/\delta}.
\end{aligned}
\tag{2.6}
$$
若不减去共同值，直接把三个式子相加，结果会多出 $3$。仅在中点，式（2.5）就告诉我们确解趋于 $f(1/2)$，而直接相加的结果趋于 $f(1/2)+3$。

减去共同值也不等于精确满足端值。记 $q=e^{-1/\delta}$，则 $v_\varepsilon(0)=-2q$，$v_\varepsilon(1)=-q$。左端的 $1$ 已经被左层抵消；剩下的 $-2q$ 是从右端伸过来的指数尾巴。右端也有同样的现象。下一步要判断的是，这些尾巴和方程本身的误差，哪一个更要紧。

## 2.3 用残差和端值验算复合近似

把近似式 $v$ 代入方程，所得的 $L_\varepsilon v-f$ 称为方程残差。边值问题还要另外检查端值。下面这个反例甚至不需要去找新的函数。

**例 2.2（残差为零，端值仍可错很多）。** 对例 2.1 的任意 $\varepsilon>0$，只取 $p_\varepsilon=f+2\varepsilon$，方程残差恰为零。但 $p_\varepsilon(1)=2+2\varepsilon$，而 $u_\varepsilon(1)=0$，所以 $E_\varepsilon(p_\varepsilon)\ge 2+2\varepsilon$。只检查方程，不能保证近似在闭区间上有效。

**命题 2.1（残差与端值的误差上界）。** 设 $\varepsilon>0$，$w\in C^2([0,1])$ 为实值函数，$R,B\ge0$。若在 $0<x<1$ 上有 $|-\varepsilon w''+w|\le R$，且 $|w(0)|,|w(1)|\le B$，则
$$
\|w\|_\infty\le\max\{R,B\}.
\tag{2.7}
$$

**证明。** 设 $M=\|w\|_\infty$。若 $M>\max\{R,B\}$，则达到 $M$ 的位置 $x_*$ 必在内部。按 $w(x_*)$ 的符号取 $z=w$ 或 $z=-w$，使 $z(x_*)=M$。此时 $z$ 在 $x_*$ 处取最大值，故 $z''(x_*)\le0$。由 $\varepsilon>0$，
$$
M=z(x_*)\le -\varepsilon z''(x_*)+z(x_*)\le R.
$$
这与 $M>R$ 矛盾。这里不需要把二阶导数估小；在正的内部最大值处，二阶项不能抵消函数值。　

**命题 2.2（首个复合式的误差阶）。** 对每个 $\varepsilon>0$，令 $u_\varepsilon$ 为式（2.1）的解，其中 $f=1+x^2$ 且两端值为零；令 $v_\varepsilon$ 由式（2.6）给出，$q=e^{-1/\sqrt{\varepsilon}}$。则
$$
E_\varepsilon(v_\varepsilon)\le\max\{2\varepsilon,2q\},
\qquad
\lim_{\varepsilon\to0^+}\frac{E_\varepsilon(v_\varepsilon)}{\varepsilon}=2.
\tag{2.8}
$$

**证明。** 式（2.6）的两个指数项都解齐次方程，而 $L_\varepsilon f=f-2\varepsilon$。因此 $w=u_\varepsilon-v_\varepsilon$ 满足 $L_\varepsilon w=2\varepsilon$，且 $w(0)=2q$、$w(1)=q$。它满足命题 2.1 的条件，取 $R=2\varepsilon$、$B=2q$，即得上界。令 $t=1/\sqrt{\varepsilon}$，由 $e^t\ge t^3/6$ 得 $q/\varepsilon=t^2e^{-t}\le6/t\to0$。

要看清这个上界能否再缩小，考察误差在中点的值。$w-2\varepsilon$ 解齐次方程，用例 2.1 的端值基底（2.2）表示，得到
$$
w(x)=2\varepsilon+(2q-2\varepsilon)S_L(x)
                       +(q-2\varepsilon)S_R(x).
\tag{2.9}
$$
在中点，两个基底函数都不超过 $e^{-1/(2\delta)}$。式（2.9）除以 $\varepsilon$ 后，后两项的系数有界，基底函数趋于零，故 $w(1/2)/\varepsilon\to2$。以中点绝对误差作下界，以式（2.8）中的估计作上界，所求比值便趋于 $2$。

这个估计也验证了换尺时构造的内解。对任意固定的 $M>0$，在 $0\le X\le M$ 上，$f(\delta X)$ 一致趋于 $1$，右端伸来的指数项绝对值不超过 $2e^{-1/\delta+M}$。所以 $v_\varepsilon(\delta X)$ 一致趋于 $U_L(X)$，而命题 2.2 保证换成确解不会改变极限。右端同理：在 $0\le Y\le M$ 上，$f(1-\delta Y)$ 一致趋于 $2$，左端的指数尾巴不超过 $e^{-1/\delta+M}$，故确解在该窗口内一致趋于 $U_R(Y)$。

## 2.4 外解再准一步，内层也要跟着改

式（2.9）表明，首个复合式的主要误差不是另一端伸来的尾巴，而是中段还少了 $2\varepsilon$。于是很容易想到把 $v_\varepsilon$ 整体抬高 $2\varepsilon$。这样确实消掉了方程残差，但新的右端值是 $2\varepsilon-q$。由于 $q/\varepsilon\to0$，仅这一个端点的误差就仍与 $\varepsilon$ 同阶。

问题在于外解抬高了，两个衰减项却仍按旧端值来定。若改用 $p_\varepsilon$ 作外部的式子，左端要抵消的是 $p_\varepsilon(0)=1+2\varepsilon$，右端要抵消的是 $p_\varepsilon(1)=2+2\varepsilon$。把两个振幅一同改掉，得到
$$
\widehat v_\varepsilon(x)
 =f(x)+2\varepsilon
 -(1+2\varepsilon)e^{-x/\delta}
 -(2+2\varepsilon)e^{-(1-x)/\delta}.
\tag{2.10}
$$

**命题 2.3（修正两个振幅后的误差）。** 对每个 $\varepsilon>0$，设 $u_\varepsilon$ 为例 2.1 中右端项为 $1+x^2$、两端值为零的边值问题（2.1）的解，$\widehat v_\varepsilon$ 由式（2.10）给出。则
$$
E_\varepsilon(\widehat v_\varepsilon)
 =(2+2\varepsilon)e^{-1/\sqrt{\varepsilon}}.
$$

**证明。** 因为 $L_\varepsilon p_\varepsilon=f$，且两个指数项解齐次方程，所以新误差的方程残差为零。直接代入两端，$\widehat v_\varepsilon(0)=-(2+2\varepsilon)q$，$\widehat v_\varepsilon(1)=-(1+2\varepsilon)q$。对 $w=u_\varepsilon-\widehat v_\varepsilon$ 应用命题 2.1，取 $R=0$、$B=(2+2\varepsilon)q$，便得到上界。又因左端的绝对误差正好等于这个上界，等号成立。

对任意固定的 $\alpha>0$，取整数 $m>2\alpha$。令 $t=1/\sqrt{\varepsilon}$，由 $e^t\ge t^m/m!$ 可知 $q/\varepsilon^\alpha\le m!t^{2\alpha-m}\to0$。因此，改动两个振幅后，剩下的误差比任何预先指定的正幂 $\varepsilon^\alpha$ 都小。若还要求端值丝毫不差，只需把式（2.10）的两个指数换成式（2.2）的 $S_L,S_R$：它们在对端恰为零。这一步在本例中恰好还原确解（2.3）；复合式则把两端局部修正的形状和它们各自的作用距离直接写了出来。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 设 $\varepsilon>0$，求 $L_\varepsilon z_\varepsilon=1+x$、$z_\varepsilon(0)=1$、$z_\varepsilon(1)=0$ 的精确解。写出两端的首项内解和接合后的复合式，并求复合式在 $[0,1]$ 上的均匀误差，不只给上界。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 对例 2.1，设 $0\le a_\varepsilon\le 1/2$，在移动区间 $I_\varepsilon=[a_\varepsilon,1-a_\varepsilon]$ 上使用外解 $u_0$。证明该区间上的最大误差趋于零，当且仅当 $a_\varepsilon/\sqrt{\varepsilon}\to\infty$。若对充分小的 $\varepsilon$ 有 $a_\varepsilon=c\sqrt{\varepsilon}$，其中 $c\ge0$ 固定，求最大误差的极限。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 保持 $L_\varepsilon z_\varepsilon=f=1+x^2$，将边值改为 $z_\varepsilon(0)=1$、$z_\varepsilon(1)=2$。证明 $\|z_\varepsilon-f\|_\infty/\varepsilon\to2$。再对每个固定的 $X\ge0$ 求
$$
\lim_{\varepsilon\to0^+}
 \frac{z_\varepsilon(\sqrt{\varepsilon}X)-f(\sqrt{\varepsilon}X)}{\varepsilon}.
$$
所得极限与左端首项内解是常数是否矛盾？

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 在例 2.1 中，证明存在与 $\varepsilon$ 无关的常数 $C>0$，使 $0<\varepsilon\le1$ 时有 $\|(u_\varepsilon-v_\varepsilon)'\|_\infty\le C\sqrt{\varepsilon}$。再证明 $\sqrt{\varepsilon}\,\|(u_\varepsilon-u_0)'\|_\infty\to2$。端点处的导数取单侧值。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 去掉命题 2.1 中的零阶项 $+w$。对 $\varepsilon>0$ 及实值 $w\in C^2([0,1])$，记 $R=\|-\varepsilon w''\|_\infty$，$B=\max\{|w(0)|,|w(1)|\}$。证明 $\|w\|_\infty\le B+R/(8\varepsilon)$。给出 $B=0$ 的非零取等例，并说明为何此时不能用一个与 $\varepsilon$ 和 $w$ 都无关的常数 $C$，使 $\|w\|_\infty\le CR$ 对所有 $0<\varepsilon\le1$ 成立。

</div>
