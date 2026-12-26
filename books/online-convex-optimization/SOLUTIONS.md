# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 由定义 1.2，实数 $g$ 属于 $\partial_K f(x)$ 当且仅当对每个 $y\in[0,1]$，
$$
(2-g)(y-x)\ge0.
$$
在 $x=0$ 处，$y-x$ 总是非负，并且可以为正，故条件等价于 $g\le2$。在 $x=1$ 处，$y-x$ 总是非正，并且可以为负，故条件等价于 $g\ge2$。当 $0<x<1$ 时，$y$ 可以取在 $x$ 的两侧，因此必须有 $2-g=0$。综上，
$$
\partial_K f(0)=(-\infty,2],\qquad
\partial_K f(1)=[2,\infty),\qquad
\partial_K f(x)=\{2\}\quad(0<x<1).
$$
每一点都可以选 $g=2$，所以 $G=2$ 足够；在任一内点又只能选 $2$，所以更小的 $G$ 不够。两个端点的次梯度集合虽然无界，但不妨碍选到满足所需上界的次梯度。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 在命题 1.6 的证明中，投影点 $p=\Pi_K(z)$ 满足 (1.2)。取其中的 $v=u$，有 $\langle z-p,u-p\rangle\le0$。展开平方即得
$$
\begin{aligned}
\|z-u\|^2
&=\|z-p\|^2+\|p-u\|^2+2\langle z-p,p-u\rangle\\
&\ge \|z-p\|^2+\|p-u\|^2.
\end{aligned}
$$
等号恰在 $\langle z-p,p-u\rangle=0$ 时成立。

例如取 $K=[0,1]^2$，$z=(-1,0)$，$u=(0,1)$。对任意 $v=(v_1,v_2)\in K$，有 $\|z-v\|^2=(1+v_1)^2+v_2^2\ge1$，且只有 $v=(0,0)$ 时取等号。因此 $p=(0,0)$。此时 $z\notin K$、$u\ne p$，而 $z-p=(-1,0)$ 与 $p-u=(0,-1)$ 正交，所求不等式取等号。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 例 1.9 中，每对轮次的决策依次是 $0,-\eta$，实际损失是 $0,\eta$，并在该对更新结束后回到 $0$。因此前 $2m$ 轮损失为 $m\eta$，第 $2m+1$ 轮在 $0$ 处付出 $0$，总损失仍是 $m\eta$。若 $m=0$，也就是直接从初值 $0$ 进行唯一的一轮。

固定点 $u$ 在每对轮次的损失之和为 $0$，在最后一个奇数轮的损失为 $u$。所以
$$
R_{2m+1}(u)=m\eta-u,\qquad R_{2m+1}^\star=m\eta+1,
$$
其中最好的固定点是 $u=-1$。若允许每轮换点，奇数轮可选 $-1$，偶数轮可选 $1$，每轮都达到最小损失 $-1$。这一新基准的总损失是 $-(2m+1)$，实际总损失比它多 $m\eta+2m+1$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 按题意放宽定理 1.8 的上界后，对每个 $u\in[a,b]$，
$$
R_T(u)\le \frac{|x_1-u|^2}{2\eta}+\frac{\eta G^2T}{2}.
$$
固定 $x_1$ 时，所有 $u$ 到 $x_1$ 的距离中，最大的一个是
$$
r(x_1)=\max\{x_1-a,b-x_1\}.
$$
因为位于 $x_1$ 左侧的点不会比 $a$ 更远，位于右侧的点不会比 $b$ 更远，而且两端点都可作为比较点。所以由这个式子得到的统一上界为
$$
\frac{r(x_1)^2}{2\eta}+\frac{\eta G^2T}{2}.
$$
对固定的 $x_1$，照定理 1.8 证明中的平方配方，将 $D$ 换成 $r(x_1)>0$，可知最小值为 $r(x_1)G\sqrt T$，在 $\eta=r(x_1)/(G\sqrt T)$ 时达到。又因为两段距离 $x_1-a$ 和 $b-x_1$ 之和恒为 $b-a$，它们的最大值至少是 $(b-a)/2$，且仅在两段等长时达到。故应取
$$
x_1=\frac{a+b}{2},\qquad
\eta=\frac{b-a}{2G\sqrt T}.
$$
最小的统一上界为 $(b-a)G\sqrt T/2$。这里最小化的是推导出的上界，并非断言每列损失下的实际后悔都在这组参数处最小。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 在实际运行之前，按给定规则递推确定一列损失。已确定前 $t-1$ 轮的反馈时，确定性规则的第 $t$ 个选择已经确定，记为 $\widehat x_t$。令
$$
s_t=
\begin{cases}
1,&\widehat x_t\ge0,\\
-1,&\widehat x_t<0,
\end{cases}
\qquad f_t(x)=s_t x.
$$
从第一轮递推到第 $T$ 轮，就预先确定了整列函数。实际运行时仍逐轮揭晓：第一轮的输入与递推时相同，因而 $x_1=\widehat x_1$；若前 $t-1$ 轮一致，第 $t$ 轮面对的历史也相同，因而 $x_t=\widehat x_t$。由归纳，每轮都有 $f_t(x_t)=|x_t|$。

对每轮的 $s_t$，取 $u=-s_t$ 就达到该轮最小值 $-1$。因此
$$
\sum_{t=1}^T f_t(x_t)-\sum_{t=1}^T\min_{u\in K} f_t(u)
=\sum_{t=1}^T (|x_t|+1)\ge T.
$$
这个基准可以随 $s_t$ 改变比较点。定理 1.8 只比较一个始终不变的 $u$；在本题中，最好的固定点的总损失是 $\min_{u\in[-1,1]}u\sum_{t=1}^Ts_t=-|\sum_{t=1}^Ts_t|$，并不总是逐轮最小值之和 $-T$。两个结论约束的是不同的损失差。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 规则 2.2 下各权重都为正，取比时归一化分母 $W_t$ 消去。从 $w_{1,i}=w_{1,j}=1$ 出发，逐轮将两个乘法因子相除，得到
$$
\frac{p_{t,i}}{p_{t,j}}
=\frac{w_{t,i}}{w_{t,j}}
=\exp\!\left(-\eta\sum_{s=1}^{t-1}(\ell_{s,i}-\ell_{s,j})\right).
$$
$t=1$ 时空和为 $0$，比值为 $1$。

在给定的两轮里，$p_1=(1/2,1/2)$，所以 $m_1=1/2$。第一轮结束后 $w_2=(1/4,1)$，故 $p_2=(1/5,4/5)$，$m_2=(4/5)(1/2)=2/5$。第二轮结束后，第一项不变，第二项乘 $4^{-1/2}=1/2$，所以 $w_3=(1/4,1/2)$，归一化得 $p_3=(1/3,2/3)$。两位专家截至第二轮的累计损失分别是 $1$ 和 $1/2$，故
$$
R_2=\left(\frac12+\frac25\right)-\frac12=\frac25.
$$

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 记 $L_*=\min_i L_{T,i}$。由命题 2.4 证明中的权重展开式 $w_{T+1,i}=e^{-\eta L_{T,i}}$，有
$$
\frac{W_{T+1}}{N}=\frac1N\sum_{i=1}^N e^{-\eta L_{T,i}}\le e^{-\eta L_*}.
$$
取对数并乘以 $-1/\eta$，得到第一条不等式，注意乘负数后方向反转。每轮权重 $p_t$ 与损失 $\ell_t$ 满足引理 2.5 的条件，故 $\log Z_t\ge-\eta m_t$。对各轮求和，再用命题 2.4 的恒等式，得 $\log(W_{T+1}/N)\ge-\eta M_T$，从而得到第二条不等式。

若某一轮的专家损失不全相同，因为该轮每个 $p_{t,i}>0$，引理 2.5 证明中的每个 $q_i(s)$ 也为正。不可能所有 $\ell_{t,i}$ 都等于 $\mu_s$，故该轮的平方和 $g''(s)$ 严格为正。两次积分且 $\eta>0$，给出该轮 $\log Z_t>-\eta m_t$。别的轮至少有非严格不等式，所以求和后第二条不等式严格成立，$M_T>L_*$。反过来，若每轮所有专家的损失都相同，加权损失就等于当轮的共同损失。累加得到 $M_T=L_{T,i}$ 对每个 $i$ 成立，故 $R_T=0$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 至少有一个 $\pi_i>0$，而更新因子为正，所以每轮 $W_t>0$，归一化后仍有合法的 $p_t$。逐轮展开得 $w_{T+1,i}=\pi_i e^{-\eta L_{T,i}}$。对 $\pi_i>0$ 的专家，因 $W_{T+1}\ge w_{T+1,i}$，有
$$
\log W_{T+1}\ge\log\pi_i-\eta L_{T,i}.
$$
命题 2.4 证明中的单轮恒等式 $W_{t+1}=W_t Z_t$ 只用到了归一化与更新式，不要求初值等权。现在 $W_1=1$，故 $\log W_{T+1}=\sum_t\log Z_t$。引理 2.5 允许个别份额为零，仍给出 $\log Z_t\le-\eta m_t+\eta^2/8$。因此
$$
\log\pi_i-\eta L_{T,i}\le-\eta M_T+\frac{\eta^2 T}{8}.
$$
移项并除以 $\eta>0$，即得所求上界。

若 $\pi_j=0$，让专家 $j$ 每轮损失为 $0$，其他专家每轮损失为 $1$。从零开始乘任何正因子都仍为零，所以每轮 $p_{t,j}=0$。学习者每轮付出 $1$，而 $L_{T,j}=0$，故相对 $j$ 的累计后悔恰为 $T$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 若 $a=b$，每项损失都等于 $a$，学习者与每位专家的累计损失都是 $Ta$，故 $R_T=0$，也满足题给上界。

若 $a<b$，令 $d=b-a>0$，$\widetilde\ell_{t,i}=(\ell_{t,i}-a)/d\in[0,1]$。在缩放后的损失上用规则 2.2，取步长 $\widetilde\eta=\eta d$，记所得原始权重为 $\widetilde w_{t,i}$。两种规则的初值都是 $1$。由
$$
e^{-\eta\ell_{t,i}}=e^{-\eta a}e^{-\widetilde\eta\widetilde\ell_{t,i}},
$$
逐轮相乘得到 $w_{t,i}=e^{-\eta a(t-1)}\widetilde w_{t,i}$。这个公共因子在归一化时消去，故两种尺度下每轮使用相同的分配。于是原尺度下，学习者和每位专家的累计损失都是相应的缩放损失乘 $d$ 再加 $Ta$。由于 $d>0$，取最佳固定专家时不改变大小次序，所以 $R_T=d\widetilde R_T$。

缩放后的损失、等权初值与正步长满足定理 2.6 的条件，因此
$$
R_T\le d\left(\frac{\log N}{\eta d}+\frac{\eta d T}{8}\right)
=\frac{\log N}{\eta}+\frac{\eta T(b-a)^2}{8}.
$$
当 $N\ge2$ 时，按定理 2.6 令缩放后的步长为 $\sqrt{8\log N/T}$，等价于在原尺度取 $\eta=\sqrt{8\log N/T}/(b-a)$。这使右端两项相等，所得界为 $(b-a)\sqrt{T\log N/2}$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 设最后实际进入的是第 $K$ 段，则 $2^K\le T<2^{K+1}$。记第 $k$ 段实际进行的轮数为 $s_k$，有 $1\le s_k\le2^k$。先固定任意一位全程比较专家 $i$。第 $k$ 段从等权初值开始，段内步长固定且为正，损失在 $[0,1]$ 内，故可用定理 2.6 对长度为 $s_k$ 的这段给出相对 $i$ 的后悔界：
$$
\frac{\log N}{\eta_k}+\frac{\eta_k s_k}{8}
\le \frac{\log N}{\eta_k}+\frac{\eta_k 2^k}{8}
=\sqrt{\frac{2^k\log N}{2}}.
$$
这里用的是定理对任意固定步长的界，并未假设最后一段走满。

把各段相对同一位专家 $i$ 的后悔相加，再选全程累计损失最小的 $i$，得到
$$
R_T\le \sqrt{\frac{\log N}{2}}\sum_{k=0}^K 2^{k/2}
=\sqrt{\frac{\log N}{2}}\frac{2^{(K+1)/2}-1}{\sqrt2-1}.
$$
舍去分子中的 $-1$，再用 $2^{K/2}\le\sqrt T$，右端不超过
$$
\frac{\sqrt{T\log N}}{\sqrt2-1}
=(1+\sqrt2)\sqrt{T\log N}.
$$

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 试探点为 $z=x-\eta g=(3,1)$。边界直线的法向量是 $(1,2)$。从 $z$ 减去一倍这个向量得到 $p=(2,-1)$，它满足 $2+2(-1)=0$，在边界上。对于任意 $v=(r,s)\in K$，
$$
\langle z-p,v-p\rangle
=\langle(1,2),(r-2,s+1)\rangle
=r+2s\le 0.
$$
半平面 $K$ 非空、闭且凸，由命题 3.3 可知 $p=\Pi_K(z)=x^+$。

比较点 $u=(1,-1)$ 可行。此时 $\|p-u\|^2=1$，$\|z-p\|^2=5$，而 $\|z-u\|^2=8$。所以距离不等式是 $6<8$，不取等。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 记 $v=(1,1)$。对任意 $x,y\in K$，展开二次项可得
$$
f_t(y)-f_t(x)-\langle\nabla f_t(x),y-x\rangle
=\|y-x\|^2+\frac12\langle v,y-x\rangle^2.
$$
线性项在左侧完全抵消。由定义 3.5，$\mu=2$ 对每轮都成立。取 $x=(0,0)$、$y=(1,-1)/\sqrt2$，两点都在 $K$ 中，且第二个平方为零。若 $\mu>2$，(3.2) 就要求左侧至少为 $\mu/2>1$，但左侧恰为 $1$。故最大的共同参数是 $2$。

梯度为 $\nabla f_t(x)=2x+\langle v,x\rangle v+c_t$。由柯西–施瓦茨不等式，对所有 $x\in K$，
$$
\|\nabla f_t(x)\|
\le 2\|x\|+\|v\|^2\|x\|+1
=4\|x\|+1\le 5.
$$
$K$ 非空、闭且凸，各损失可微延拓到整个平面，所以定理 3.6 可取 $\mu=2$、$G=5$。步长为 $1/(2t)$，所得上界是
$$
R_T^\star\le \frac{25}{4}H_T\le \frac{25}{4}(1+\log T).
$$

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 固定 $u\in K$，记 $D_t=\|x_t-u\|^2$。式 (3.3) 只使用了命题 3.4 和强凸下界，因而对新步长也成立。对 $2\le t\le T$，$D_t$ 在第 $t-1$ 轮的系数为 $-\eta_{t-1}^{-1}/2$，在第 $t$ 轮的系数为 $(\eta_t^{-1}-\mu)/2$。两者相加为零等价于
$$
\eta_t^{-1}=\eta_{t-1}^{-1}+\mu.
$$
从 $t=1$ 开始递推，得到 $\eta_t^{-1}=\eta_1^{-1}+\mu(t-1)=\mu t+\beta$。

此时累加 (3.3)，只剩首项、末项和梯度平方项。用 $\|g_t\|\le G$，得到
$$
R_T(u)\le \frac{\beta}{2}D_1-\frac{\mu T+\beta}{2}D_{T+1}
+\frac{G^2}{2}\sum_{t=1}^T\frac1{\mu t+\beta}.
$$
当 $\beta\ge 0$ 时，末项中的距离系数为负，且 $1/(\mu t+\beta)\le 1/(\mu t)$。舍去负的距离项，再用定理 3.6 证明中的调和和式估计，得到
$$
R_T(u)\le \frac{\beta}{2}\|x_1-u\|^2
+\frac{G^2}{2\mu}(1+\log T).
$$
对固定的 $x_1,u,\beta$，第一项不随 $T$ 增长。取 $\beta=0$ 才能让初始距离项的系数也为零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 平均损失为 $\bar f(x)=\frac14(x-1)^2$，满足
$$
\bar f(y)-\bar f(x)-\bar f'(x)(y-x)=\frac14(y-x)^2.
$$
所以由定义 3.5，它是 $\frac12$-强凸的。但前 $m$ 轮各自没有正曲率，梯度也全为零，因此 $x_{m+1}=0$。

从第 $m+1$ 轮起，$0<2/t<1$，试探点 $(1-2/t)x_t+(2/t)\cdot 1$ 是 $x_t$ 与 $1$ 的凸组合，已经在 $K$ 内。令 $q_t=1-x_t$，则 $q_{m+1}=1$，且 $q_{t+1}=(1-2/t)q_t$。对 $m+1\le t\le 2m$，
$$
q_t=\frac{m(m-1)}{(t-1)(t-2)}.
$$
右端在 $t=m+1$ 时等于 $1$；乘以 $(t-2)/t$ 后正好得到下一轮的右端，故公式成立。因为 $t-1\le 2m$，$t-2\le 2(m-1)$，所以 $q_t\ge 1/4$。比较点 $1$ 每轮损失都是零。后 $m$ 轮每轮损失至少为 $\frac12(1/4)^2=1/32$，故 $R_T(1)\ge m/32=T/64$。实际梯度范数仍至多为 $1$；缺少的是每轮都能使用的同一个正强凸参数。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 每组三轮的理想值之和为零，平方和为 $2$，故固定使用 $u$ 的累计损失为 $\frac{3n}{2}u^2+n$，最佳固定点是 $0$。每轮的平方损失按定义 3.5 都是 $1$-强凸的，且 $|x_t-a_t|\le 2$，满足定理 3.6 的条件。

试探点为 $(1-1/t)x_t+a_t/t$，是两个可行点的凸组合，不会被投影改变。第一轮更新给出 $x_2=a_1$；把上一轮的均值代入更新式，可归纳得到
$$
x_{t+1}=\frac1t\sum_{s=1}^t a_s\qquad(1\le t\le T).
$$
因此，在第 $k$ 组三轮中，实际选择依次为 $0$、$1/(3k-2)$、$1/(3k-1)$。相对于固定点 $0$，第一轮的损失差为零，第二轮的中心为零，损失差非负。第三轮的中心为 $-1$，损失差为
$$
f_{3k}(x_{3k})-f_{3k}(0)
=x_{3k}+\frac12x_{3k}^2
\ge \frac{1}{3k-1}\ge \frac{1}{3k}.
$$
累加得到 $R_T^\star\ge H_n/3$。又因为在每个区间 $[k,k+1]$ 上 $1/s\le 1/k$，所以 $H_n\ge\int_1^{n+1}ds/s=\log(n+1)$。

这说明定理 3.6 对这套更新给出的对数上界，通常不能替换成与轮数无关的常数。它不是这条序列上所有算法的下界：例如每轮都选 $0$ 的算法在这里恰好与最佳固定点打平。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 按定义 4.3，第一轮用初始权重报告
$$
p_1=\frac13\cdot\frac14+\frac23\cdot\frac12=\frac5{12}.
$$
标签为 $0$，所以按两位专家给 $0$ 的概率更新，份额变为 $(1/4,1/3)$，归一化得到第二轮的权重 $(3/7,4/7)$。因此
$$
p_2=\frac37\cdot\frac12+\frac47\cdot\frac14=\frac5{14}.
$$
第二轮标签为 $1$，所以更新后的份额为 $(1/8,1/12)$。归一化得到第三轮的权重 $(3/5,2/5)$，于是
$$
p_3=\frac35\cdot 1+\frac25\cdot\frac12=\frac45.
$$
混合者给三个实际标签的概率乘积为 $(7/12)(5/14)(4/5)=1/6$，累计损失为 $\log 6$。两位专家的概率乘积分别为 $(3/4)(1/2)(1)=3/8$ 和 $(1/2)(1/4)(1/2)=1/16$，所以 $A$ 的累计损失较小，为 $\log(8/3)$。混合者比他多付 $\log 6-\log(8/3)=\log(9/4)$。专家 $A$ 的初始份额为 $1/3$ 且损失有限，命题 4.5 给出的上界是 $\log 3$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 一轮至多新增一位曾给实际标签报过零概率的正初始份额专家。因此，到第 $t$ 轮结束，这样的专家至多有 $t$ 位。当 $t<k$ 时，至少还有一位正初始份额的专家在全部 $t$ 轮都给实际标签正概率。由命题 4.5 的支持条件，$L_t$ 有限。

取 $k$ 位专家和 $k$ 轮，初始份额均为 $1/k$，每轮的实际标签都为 $1$。第 $t$ 轮让专家 $t$ 报 $0$，其余专家都报 $1/2$。每轮恰好有一位专家给实际标签报零，其余 $k-1$ 位给正概率。到第 $k$ 轮结束，每一位专家都恰好报过一次零，因此没有一位满足命题 4.5 的支持条件，$L_k=+\infty$。由前一段，第 $k-1$ 轮及以前的累计损失均有限。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 因为 $L_{i,T}$ 有限且 $\pi_i>0$，专家 $i$ 在命题 4.4 的似然和中贡献了一个正项。取负对数在正数上严格递减，所以命题 4.5 中取等，恰好是似然和等于这一项的时候。其余项均非负，且初始份额都为正，因此取等当且仅当每一位 $j\ne i$ 的似然都为零。换言之，其他每位专家都至少有一轮给实际标签报过零概率。

只预测一轮，令标签为 $1$，专家 $i$ 报 $1/2$，其他专家都报 $\delta$，其中 $0<\delta<1/2$。混合者报 $\pi_i/2+(1-\pi_i)\delta$，于是
$$
L_1-L_{i,1}
=-\log\bigl(\pi_i+2(1-\pi_i)\delta\bigr).
$$
由于 $N\ge2$ 且初始份额都为正，$\pi_i<1$。这个差值严格小于 $\log(1/\pi_i)$，但当 $\delta$ 从正侧趋于零时，它趋于 $\log(1/\pi_i)$。所以即使排除端点报告，也不能统一降低这个上界。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 固定 $y$，对 $p$ 求二阶导数，得到 $8+12(p-y)^2\ge 8$。按第 4.5 节的二阶导数判据，减去 $4p^2$ 后所得函数在 $[0,1]$ 上凸；对它应用切线下界，就得到曲率参数为 $8$ 的强凸不等式。

等权混合的报告为 $1/2$。当标签为 $0$ 时，两位专家的损失分别是 $0$ 和 $5$，混合报告的损失是 $17/16$。因此
$$
\exp(-17/16)<\frac12<\frac{1+\exp(-5)}2.
$$
左边第一个不等式用到 $\log 2<1<17/16$。所以，先混合报告再对损失取负指数，得到的数严格小于先取负指数再混合所得的数。命题 4.4 的单轮等式不成立；甚至想用「左边不小于右边」来代替等式，从而给混合损失取一个上界，在这个例子里也行不通。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 第 $t$ 轮看到学习者的报告 $p_t$ 后，若 $p_t\le 1/2$，就选标签 $1$；若 $p_t>1/2$，就选标签 $0$。两种情况下，学习者给实际标签的概率都不大于 $1/2$。由定义 4.1，每轮损失至少是 $\log 2$，若所给概率为零则损失为 $+\infty$。所以累计损失至少为 $m\log 2$。

选出的 $m$ 个标签组成一个二进制串。与这个串对应的专家在每一轮都给实际标签概率 $1$，累计损失为零。损失非负，所以他就是一位最好的固定专家。于是学习者与最好的固定专家的损失差至少为 $m\log 2$。

这组专家共有 $N=2^m$ 位。对任何实际标签序列，都有一位专家损失为零，因此用均匀初始份额时，命题 4.5 的上界适用，正好是 $\log N=m\log 2$。在这组专家和规定的逐轮顺序下，即使换一种预测规则，也不能保证严格小于这个数的比较界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 对每个 $i$，把 $p_i-e_y$ 写成 $(p_i-\bar p)+(\bar p-e_y)$，然后展开平方范数：
$$
B(p_i,y)=\|p_i-\bar p\|_2^2
+2\langle p_i-\bar p,\bar p-e_y\rangle+B(\bar p,y).
$$
乘上 $w_i$ 再求和，交叉项因 $\sum_i w_i(p_i-\bar p)=0$ 而消失，最后一项因 $\sum_i w_i=1$ 而保留为 $B(\bar p,y)$。这就得到所求的等式。右边各项均非负，故左边为零当且仅当每位正权重专家都报 $\bar p$；零权重专家不受限制。

构造例子时，令两位专家分别报 $(1/2,1/4,1/4)$ 和 $(1/4,1/2,1/4)$，每轮结果都是 $1$。两人的单轮损失分别为 $3/8$ 和 $7/8$。固定各取一半时，预报为 $(3/8,3/8,1/4)$，损失为
$$
(5/8)^2+(3/8)^2+(1/4)^2=\frac{19}{32}.
$$
所以相对第一位专家，每轮多付 $19/32-3/8=7/32$，$T$ 轮共多付 $7T/32$。固定平均虽然降低了相对于专家平均损失的计分，却没有追上较好的专家。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 取 $\widetilde\eta=\eta/a$。对任意 $p,y$，有
$$
e^{-\widetilde\eta\widetilde B(p,y)}=e^{-\eta B(p,y)}.
$$
原来的 $\eta$ 满足命题 5.3 的条件，故右边对每个固定的 $y$ 都是凹函数。按定义 5.2，$\widetilde B$ 是 $\widetilde\eta$-指数凹的。

新单位下专家的累积损失是 $\widetilde L_{t,i}=aL_{t,i}$，所以每个未归一化权重 $\pi_i e^{-\widetilde\eta\widetilde L_{t-1,i}}$ 与原来完全相同。归一化后的权重以及集成预报也相同，因而 $\widetilde L_T=aL_T$。把定理 5.4 的遗憾界乘以 $a$，可得对每个 $\pi_i>0$，
$$
\widetilde L_T-\widetilde L_{T,i}\le
\frac{a}{\eta}\log\frac1{\pi_i}
=\frac1{\widetilde\eta}\log\frac1{\pi_i}.
$$
当 $a=1/2$、$\eta=1/8$ 时，$\widetilde\eta=1/4$，上界为 $4\log(1/\pi_i)$。这个数值减半是因为损失单位变了，预报并没有改变。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 至少有一位正权重专家取得 $L_*$，所以 $S$ 非空，$\pi(S)>0$。对每个 $i\in S$，由 $L_{T,i}\le L_*+\delta$ 和 $\eta>0$ 可知 $e^{-\eta L_{T,i}}\ge e^{-\eta(L_*+\delta)}$。将这些项一起保留在势中，得到
$$
Z_T\ge\sum_{i\in S}\pi_i e^{-\eta L_{T,i}}
\ge \pi(S)e^{-\eta(L_*+\delta)}.
$$
再用定理 5.4 的 $L_T\le -\eta^{-1}\log Z_T$，得到
$$
L_T\le L_*+\delta+\frac1\eta\log\frac1{\pi(S)}.
$$
均匀初始权重下，若有 $m$ 位专家并列最优，取 $\delta=0$ 就有 $\pi(S)=m/N$，故 $L_T-L_*\le \eta^{-1}\log(N/m)$。这里起作用的是这些最优专家合计的初始权重，而不只是其中一位的权重。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 每一对轮次中，两位专家各错一次，错时损失为 $2$，对时为零。因此在每一对轮次开始时，两位专家的累积损失相同。按定理 5.4 的权重公式，此时两人的权重各为 $1/2$。第一轮结果是 $1$，集成报 $(1/2,1/2)$，损失为 $1/2$。

这一轮后，第一位的权重乘以 $1$，第二位的乘以 $e^{-2\eta}=e^{-1/4}$。所以在这一对的第二轮，第一位的归一化权重为
$$
u=\frac{1}{1+e^{-1/4}}>\frac12.
$$
集成报 $(u,1-u)$，实际结果是 $2$，损失为 $u^2+(-u)^2=2u^2$。

逐轮事后挑选的参照者，每次都能选到恰好报对的专家，故总损失为零。相对它的遗憾就是 $m(1/2+2u^2)>m$，随轮数线性增长。这不矛盾：定理比较的是固定专家中最好的总损失，本题里两位固定专家的总损失都是 $2m$，不是零。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 固定一个结果 $y$，令 $F(p)=e^{-B(p,y)/8}$，$c=e^{-1/4}/8$。对任一线段 $p+sv$，由式 (5.3) 在 $\eta=1/8$ 时的估计和式 (5.1) 的上界，
$$
\frac{d^2}{ds^2}F(p+sv)
\le -\frac18 F(p+sv)\|v\|_2^2
\le -c\|v\|_2^2.
$$
加入 $(c/2)\|p+sv\|_2^2$ 正好给二阶导数补上 $c\|v\|_2^2$。所以 $F(p)+(c/2)\|p\|_2^2$ 沿每条线段都是凹的。

对任意有限加权预测 $\bar p=\sum_i w_i p_i$，记 $A=\sum_i w_i F(p_i)$。对上面的凹函数使用 Jensen 不等式，得到
$$
F(\bar p)-A
\ge \frac c2\left(\sum_i w_i\|p_i\|_2^2-\|\bar p\|_2^2\right)
=\frac c2\sum_i w_i\|p_i-\bar p\|_2^2.
$$
最后一步按练习 5.1 的同样方法展开平方，交叉项因 $\sum_i w_i(p_i-\bar p)=0$ 而消失。又因为 $0<A\le F(\bar p)\le 1$，而 $\log x$ 在 $(0,1]$ 上的导数为 $1/x\ge 1$，所以 $\log F(\bar p)-\log A\ge F(\bar p)-A$。换回损失的单位，
$$
-8\log A-B(\bar p,y)
=8\bigl(\log F(\bar p)-\log A\bigr)
\ge \frac{e^{-1/4}}2\sum_i w_i\|p_i-\bar p\|_2^2.
$$

在第 $t$ 轮，以 $p_t$ 作 $\bar p$、以 $y_t$ 作 $y$。由式 (5.5)，此时 $A=Z_t/Z_{t-1}$，右边的平方距离之和就是 $V_t$。逐轮相加并用 $Z_0=1$，得到
$$
L_T+\frac{e^{-1/4}}2\sum_{t=1}^T V_t\le -8\log Z_T.
$$
最后，对任意 $\pi_i>0$，用式 (5.4) 的第二个不等式界定右侧，再减去 $L_{T,i}$ 和分歧项，就得到所求的界。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** $h''(s)=e^s\ge1$ 对 $[0,1]$ 成立；把二阶 Taylor 余项写成沿线段的积分得到 $D_h(u,x)\ge(u-x)^2/2$。指定三点下，左式为 $(\sqrt e-1)/2$。三个散度分别是
$$
D_h(1,0)=e-2,\qquad D_h(1,1/2)=e-\tfrac32\sqrt e,\qquad
D_h(1/2,0)=\sqrt e-\tfrac32 .
$$
第一个减去后两个同样是 $(\sqrt e-1)/2$。但 $D_h(0,1)=1-e+e=1$，不同于 $D_h(1,0)=e-2$；散度记的是从所选切点出发的一阶余量。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 展开可得 $D_h(u,x)=\tfrac12\sum_i\lambda_i(u_i-x_i)^2$。因此定义 $\|v\|_\lambda=(\sum_i\lambda_i v_i^2)^{1/2}$，强凸下界恰取等。把 $g_i v_i$ 写成 $(g_i/\sqrt{\lambda_i})(\sqrt{\lambda_i}v_i)$ 并用 Cauchy–Schwarz，取 $v_i$ 正比于 $g_i/\lambda_i$ 可取等，故 $\|g\|_{\lambda,*}=(\sum_i g_i^2/\lambda_i)^{1/2}$。目标在盒子上逐坐标分离；先配方找无约束中心 $x_{t,i}-\eta g_{t,i}/\lambda_i$，再把它截断到 $[a_i,b_i]$。定理 6.1 给出
$$
R_T(u)\le \frac{1}{2\eta}\sum_i\lambda_i(u_i-x_{1,i})^2
+\frac{\eta}{2}\sum_{t=1}^T\sum_i g_{t,i}^2/\lambda_i .
$$

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 乘法因子依次是 $1,1/2,1/4$，归一化后得 $(4/7,2/7,1/7)$。初始概率为 $1/3$，向任何顶点 $e_i$ 的散度按式（6.3）都是 $\log3$。给梯度各坐标加 $7$，未归一化的每项同乘 $e^{-7}$，分子分母抵消；初值散度也没有改变。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 第 $t$ 轮从各坐标减去 $c_t=(\max_i\ell_{t,i}+\min_i\ell_{t,i})/2$。这不会影响单纯形上的损失差，也不改变式（6.4）的分配；得到的梯度满足 $\|\ell_t-c_t\mathbf1\|_\infty\le L/2$。均匀初值下任意比较点初始散度不超过 $\log d$，故式（6.2）的右侧可取 $(\log d)/\eta+\eta T L^2/8$。令两项相等，取 $\eta=\sqrt{8\log d/(TL^2)}$，得到 $L\sqrt{T\log d/2}$。每个 $c_t$ 只需在该轮损失公布后计算，不破坏时序。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 记当前误差 $e_t=\langle v_t,p_t\rangle-y_t$。由链式法则 $g_{t,i}=e_t v_{t,i}$，所以更新以 $e^{-\eta e_t v_{t,i}}$ 乘旧权重并归一化。$p_t$ 是概率向量，故 $|\langle v_t,p_t\rangle|\le1$，再由 $|y_t|\le1$ 得 $\|g_t\|_\infty\le2$。当 $d\ge2$ 时，取 $\eta=\sqrt{\log d/(2T)}$，式（6.2）给
$$
R_T(u)\le\frac{\log d}{\eta}+2T\eta=2\sqrt{2T\log d}.
$$
$d=1$ 时只有一个决策，后悔量为零。误差 $e_t$ 可正、可负，也可为零；直接用 $v_t$ 更新不仅丢失其大小，还可能把下降方向弄反。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 依次累加平方得 $s_t=0,3,3,5$。分式和为 $0+9/3+0+16/5=31/5$，不超过 $10$。更一般地，当分母正时，
$$
g_t^2/s_t=(s_t-s_{t-1})(1+s_{t-1}/s_t).
$$
右侧括号在 $[1,2]$，所以总和夹在 $\sum_t(s_t-s_{t-1})=s_T-\delta$ 与其两倍之间。零尺度轮的差和分式均为零，不改变两侧。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 此处 $\eta_i=\sqrt2$。首轮尺度为 $(1,0)$，首坐标截断到 $-1$，得 $x_2=(-1,0)$；第二轮尺度 $(1,2)$，第二坐标截断到 $1$，得 $x_3=(-1,1)$；第三轮尺度 $(\sqrt2,2)$，首坐标增加 $1$，得 $x_4=(0,1)$。交出的三个决策是 $x_1,x_2,x_3$，损失分别为 $0,0,1$。系数总和 $(0,-2)$ 的固定最小损失为 $-2$，任意第二坐标为 $1$ 的点达到；后悔量为 $3$。式（7.3）给出的上界是 $\sqrt2(2\sqrt2+2\cdot2)=4+4\sqrt2$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 设共同宽度为 $D>0$，共有 $d$ 个坐标，活动坐标的共同平方和为 $S>0$。坐标界为 $\sqrt2D k\sqrt S$，统一尺度用直径 $D\sqrt d$、梯度平方和 $kS$，得到 $\sqrt2D\sqrt{dkS}$。后者是前者的 $\sqrt{d/k}$ 倍；$1\le k\le d$ 时仅 $k=d$ 相等。它比较的是一列给定梯度上的两个证明上界，不等于实际损失，也不能保证两算法会访问相同点并获得相同梯度。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 记两系统当前点对应。若用 $y$ 表达同一个损失，则 $g_{x,i}=c_i g_{y,i}$；在先前各点也对应的归纳假设下，取 $\delta_i=0$ 时 $s_{t,x,i}=c_i s_{t,y,i}$。此外 $D_{y,i}=c_iD_{x,i}$，$\eta_{y,i}=c_i\eta_{x,i}$，所以在 $y$ 中的试探步恰为在 $x$ 中试探步的 $c_i$ 倍。正仿射变换与区间截断交换，零尺度坐标也同时不动。由对应初值归纳，所有决策对应。若给两者填相同正数 $\delta_i$，通常有 $s_{t,x,i}\ne c_i s_{t,y,i}$，因而会失去对应；要保持它，正起始尺度应满足 $\delta_{x,i}=c_i\delta_{y,i}$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 首轮试探点 $1-2/2=0$，所以 $x_2=0$；第二轮梯度为零，$x_3=0$。对 $u=0$，加权势差是 $2(1^2-0^2)+1(0^2-0^2)=2$，而 $D^2s_T=1^2\cdot1=1$，界失效。分部求和本身仍是恒等式；问题在于中间出现 $(s_2-s_1)d_2^2$ 的负系数，不能用 $d_2^2\le D^2$ 推它不大于 $(s_2-s_1)D^2$。本章历史平方和产生的正是所需的非降尺度。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 逐次减去 $\eta g_t$ 再截到 $[-1,1]$，得到决策 $(0,-1/2,-1,-1/2)$。学习者总损失 $0-1/2+1+1/2=1$。四轮斜率之和为零，任何固定点的总损失都为零，故固定后悔量为 $1$。逐轮比较点可取 $(-1,-1,1,1)$，其总损失为 $-4$；动态后悔量为 $1-(-4)=5$，路径仅在中间移动一次，长度为 $2$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 用给定预算将右侧写成 $8/(2\eta)+9\eta/2$。令两项相等，取 $\eta=\sqrt{8/9}=2\sqrt2/3$，上界为 $\sqrt{8\cdot9}=6\sqrt2$。若比较点固定，则 $P_T=0$，代价的第一项改为 $4/(2\eta)$。这时选 $\eta=2/3$，上界是 $\sqrt{4\cdot9}=6$。不同路径预算改变的是移动的代价，并非梯度界突然改变。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 在 $[0,D]$ 上取 $x=0,u=D,v=D-\epsilon$，$0<\epsilon<D$。于是
$$
\frac{|\|x-u\|^2-\|x-v\|^2|}{\|u-v\|}
=\frac{D^2-(D-\epsilon)^2}{\epsilon}=2D-\epsilon .
$$
令 $\epsilon\downarrow0$，所得比值趋于 $2D$。所以虽然在 $u\ne v$ 的这组点上没有达到 $2D$，任何严格更小的统一常数都会被足够小的 $\epsilon$ 反驳。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 学习者在揭晓 $\sigma_t$ 前选点，故 $\mathbb E[\sigma_t x_t]=0$。逐轮最好是 $u_t=-\sigma_t$，每轮损失 $-1$，期望后悔量正是 $T$。相邻符号以概率 $1/2$ 不同，比较点每次改变则移动 $2$，故 $\mathbb E P_T=2\cdot(1/2)(T-1)=T-1$。最佳固定点的累计损失为 $-|\sum_t\sigma_t|$，因此期望固定后悔量为 $\mathbb E|\sum_t\sigma_t|\le(\mathbb E(\sum_t\sigma_t)^2)^{1/2}=\sqrt T$。两种比较可能给完全不同的结论，即使算法和损失序列没有变。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** $S_j=\pm2$ 各有概率 $1/4$，等于零的概率为 $1/2$，所以 $\mathbb E|S_j|=1$。各块比较点独立，分别以概率 $1/4,1/2,1/4$ 取 $-1,0,1$。相邻两块出现一端为零一端非零的概率为 $1/2$，移动长为 $1$；出现两个反号非零点的概率为 $1/8$，移动长为 $2$。其余不动，所以 $\mathbb E P_T=(1/2+2/8)(B-1)=3(B-1)/4$。学习者期望损失为零，故实际期望后悔量为 $B$；命题中的统一下界为 $\sqrt{B(2B)}/(12\sqrt2)=B/12$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 因 $y_t\in K$，对它投影不会变化，所以 $m_t=0$ 时 $x_t=y_t$。下一锚点是 $y_{t+1}=\Pi_K(y_t-\eta g_t)$，亦即下一轮的决策，故只有普通投影次梯度一步。此时 $V_T=\sum_t\|g_t\|^2$，最后的负项因 $x_t=y_t$ 恒为零，(9.4) 正好成为 (8.2)。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 预报依次为 $(0,1,1,-1)$。锚点更新的结果是 $(y_2,y_3,y_4,y_5)=(-1/2,-1,-1/2,0)$；实际出手为 $(x_1,x_2,x_3,x_4)=(0,-1,-1,0)$，其中第三轮的预报点从 $-3/2$ 被截回 $-1$。累计损失为 $0-1+1+0=0$，预测误差平方和为 $1+0+4+0=5$。普通投影由练习 8.1 得累计损失 $1$；这一序列上预报更新总共少付 $1$，但转折轮的预报并不准确，不能把比较结论推广成每轮都严格更好。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 首轮误差平方至多为 $G^2$；后续不改变斜率就没有误差，每次改变至多产生 $(2G)^2$，所以 $V_T\le G^2(1+4s)$。若 $G>0$，固定比较点有 $P_T=0$，去掉式 (9.4) 的非正项并用预算，可选
$$
\eta=\frac{D}{G\sqrt{1+4s}},\qquad
R_T\le DG\sqrt{1+4s}.
$$
算法需要事先知道 $D,G$，以及 $s$ 或其上界，才能照这个数值选步长；若这些改变只有事后才知道，保留 (9.4) 而不倒填步长。若 $G=0$，线性损失与决策无关，后悔量为零，无须调参。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 加减 $\nabla f_t(x_{t-1})$，由 Lipschitz 和上确界的定义，
$$
\|g_t-g_{t-1}\|
\le L\|x_t-x_{t-1}\|+A_t .
$$
平方后用 $(a+b)^2\le2a^2+2b^2$ 即得。比如所有 $f_t(x)=x^2/2$，可行集为 $[-1,1]$；普通投影取 $x_1=1,\eta=1/2$ 时，$x_2=1/2$，两次梯度是 $1$ 和 $1/2$。函数没有变化，所有 $A_t$ 都是零，但在不同点取得的梯度不同。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 比较点每次最多移动 $D$，所以 $P_T\le MD$。用 (9.4) 去掉非正项，右边不超过 $D^2(1+2M)/(2\eta)+\eta E/2$。两项配平给
$$
\eta=D\sqrt{(1+2M)/E},\qquad R_T\le D\sqrt{(1+2M)E}.
$$
$M=0$ 时为 $D\sqrt E$。$E$ 只约束学习者的预报：例如轮前就能知道即将使用的每一个线性斜率时，预报误差为零，但事后比较者仍可在斜率突然反号时切换到另一端。$E$ 小并不意味着比较对象少动。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

乘步幅后，未归一的两个权为 $1/8,1/4$，所以混合系数是 $1/3,2/3$。损失是 $2/3$，两个相对损失是 $2/3,-1/3$。更新得到
$$
w_{2,1}=\tfrac12(1+\tfrac14\cdot\tfrac23)=\tfrac7{12},
\qquad
w_{2,2}=\tfrac12(1-\tfrac12\cdot\tfrac13)=\tfrac5{12}.
$$
若随后只有第二个发言，算法采用它的意见，第二个相对损失为零。第一个不更新，所以两个权都保持原值。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

设 $h(u)=\log(1+u)-u+u^2$，则 $h(0)=0$，且
$$
h'(u)=\frac1{1+u}-1+2u=\frac{u(1+2u)}{1+u}.
$$
分母在所需区间严格为正。导数在 $(-1/2,0)$ 为负、在 $(0,1/2]$ 为正，因此 $h$ 的唯一最小点为零，等号只在 $u=0$ 时成立。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

设发言次数为 $L=\lceil T/2\rceil$，初始代价 $C=\log(1/w_{1,i})$。每个发言相对损失绝对值至多一，因此 (10.4) 的界不超过 $C/\eta+\eta L$。当 $C>0$ 且 $L\ge4C$，取 $\eta=\sqrt{C/L}$ 即给 $2\sqrt{CL}$；若 $L<4C$，将步幅截为 $1/2$，并用损失差本身至多 $L\le2\sqrt{CL}$ 即可。若 $C=0$，只有这个正初始权为一的对象，比较没有损失差。偶数轮对象不发言，(10.3) 的权不变，定义与界都不计这些轮的损失。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

取 $\eta_1=1/4,\eta_2=1/2$，两损失分别是 $1,0$。若只按初始的两个 $1/2$ 加权，算法损失为 $1/2$。于是更新后总权为
$$
\tfrac12(1-\tfrac14\cdot\tfrac12)
+\tfrac12(1+\tfrac12\cdot\tfrac12)=1+\tfrac1{16}>1 .
$$
原因是算法损失等于未乘步幅时的平均，却大于按 $\eta_iw_i$ 加权的平均；引理 10.1 的总权变化项就从非正变成了正。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

二者的初始代价为 $C_1=\log 2$ 和 $C_2=\log16=4\log2$。最小化 $C_i/\eta_i+\eta_i L$，不截断时的步幅为 $\eta_i=\sqrt{C_i/L}$，所得界为 $2\sqrt{C_iL}$。故第二个对象的步幅是第一个的两倍，界也为两倍，虽其初始权重只有第一个的八分之一。代价依赖的是初始权重的对数，而不是其倒数。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

极大分解为 $[6,6],[7,8],[9,12],[13,13]$。例如 $[7,8]$ 的父块是 $[5,8]$，不含于 $I$；$[9,12]$ 的父块 $[9,16]$ 同样不含于 $I$。两单轮各自的同长兄弟都不在 $I$ 中。平方根和为 $1+\sqrt2+2+1=4+\sqrt2$，只有长度一用了两块。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

所有长度是 $2^j$，其中 $0\le j\le\lfloor\log_2T\rfloor$。给定一层，块已对齐并彼此不交，所以指定时刻最多一个该层块活跃。总层数给所述界。在第 $1$ 轮，每一层都有首块 $[1,2^j]$ 活跃，且它们都没有超出 $T$，因此第 $1$ 轮达到上界。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

两个意见的损失同为零，它们的凸组合是 $0$，损失却为 $1$。所以 $f(\frac12(-1)+\frac12(1))=1>0=\frac12 f(-1)+\frac12 f(1)$，违反 (10.2)。在外层更新中，此时每个相对损失都是正的一，总权变化 $\sum_i\eta_iw_i$ 为正而不是非正。于是不能使用引理 10.1 控制最后的权重，也就不能照搬 (10.4) 的证明。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

将比较路径按改变位置切成 $k\le S+1$ 个非空区间，长度为 $L_1,\ldots,L_k$，总和为 $T$。在每段内用它自己的固定比较点应用 (11.3)，于是总后悔至多
$$
C_{\mathrm d}\bigl(DG+2\sqrt{\log(2T)}\bigr)\sum_{i=1}^k\sqrt{L_i}
\le C_{\mathrm d}\bigl(DG+2\sqrt{\log(2T)}\bigr)\sqrt{(S+1)T},
$$
末步是 Cauchy–Schwarz。全程只运行同一个多尺度算法，不需预知改变时刻。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

取 $K=[-1,1]$、两个基础决策 $-1,1$、两者混合点 $0$。令 $f_+(x)=(1+x)/2$ 和 $f_-(x)=(1-x)/2$，皆为取值在 $[0,1]$ 的凸损失。它们在算法所选点 $0$ 都报出 $1/2$；但两意见的损失在第一种是 $0,1$、在第二种是 $1,0$。因而 (10.3) 对第一个意见应当分别增加、减少权重，对第二个意见则相反。在只读到 $1/2$ 的反馈下，两种情况无法区分，这套逐意见更新不能直接执行。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**12.1 解。** 内缩因子是 $1-\delta/r=3/4$，所以 $K_\delta=[-3/2,3/2]\times[-3/4,3/4]$。设 $v=(v_1,v_2)$ 且 $\|v\|=1$，则 $|v_i|\le1$。两个试探点第一坐标都在 $[5/4,7/4]\subseteq[-2,2]$，第二坐标都在 $[1/2,1]\subseteq[-1,1]$。不内缩而从 $(2,1)$ 向 $(0,1)$ 试探，会到达 $(2,5/4)$，已出界。比较点 $(2,-1)$ 到其代表点 $(3/2,-3/4)$ 的位移是 $(-1/2,1/4)$，长度为 $\sqrt5/4$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**12.2 解。** 令 $q=x-a$。若 $|q|\ge\delta$，函数在试探区间上没有换符号，两个平均都等于 $|q|$。若 $|q|\le\delta$，球平均是
$$
\frac{1}{2\delta}\left(\int_{q-\delta}^0 (-s)\,ds+\int_0^{q+\delta}s\,ds\right)
=\frac{\delta^2+q^2}{2\delta}.
$$
球面平均等于 $\big((\delta+q)+(\delta-q)\big)/2=\delta$。二者之差在这段为 $S_\delta-F_\delta=(\delta^2-q^2)/(2\delta)$，非负且在 $q=0$ 取最大值 $\delta/2$，其余 $q$ 严格较小；若只在可行子集上比较，最大值 $\delta/2$ 需要 $x=a$ 本身允许两端试探。这在可行时恰好达到 (12.3) 第一式的一维上界。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**12.3 解。** 反射对称性给 $\mathbb E U=0$，以及 $\mathbb E[U_iU_j]=0$（$i\ne j$）；坐标置换对称性和 $\sum_iU_i^2=1$ 给 $\mathbb E U_i^2=1/d$。代入
$$
G_1=(dc/\delta)U+d\langle a,U\rangle U,\qquad G_2=d\langle a,U\rangle U,
$$
二者的期望都等于 $a$。用 $\|U\|=1$，再展开方差为 $\mathbb E\|G_i\|^2-\|a\|^2$，得到
$$
\mathbb E\|G_1-a\|^2=\frac{d^2c^2}{\delta^2}+(d-1)\|a\|^2,\qquad
\mathbb E\|G_2-a\|^2=(d-1)\|a\|^2.
$$
其中 $c=b+\langle a,x\rangle$，故改变 $b$ 可能放大或减小第一式，却不会改变第二式。即便 $a=0$，单点也可能给出大而方向随机的估计，双点则恒为零。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**12.4 解。** $G_1$ 在 $U=1$ 时等于 $(x+\delta)^2/\delta$，在 $U=-1$ 时等于 $-(x-\delta)^2/\delta$，两者概率均为 $1/2$，平均等于 $2x$。$G_2$ 对任何一个方向都给出 $( (x+\delta)^2-(x-\delta)^2)/(2\delta)=2x$：方向反号时，差分分子与外面的 $U$ 同时反号。$V$ 在 $[-1,1]$ 上均匀，$\mathbb EV=0,\ \mathbb EV^2=1/3$；$U^2=1$。所以 $F_\delta=x^2+\delta^2/3$、$S_\delta=x^2+\delta^2$，后一式多 $2\delta^2/3$。双点恰好给出 $F_\delta'=2x$，在一维的这个例子里没有方向引起的随机误差。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**12.5 解。** $G_1=(U+U^2)/(2\delta)$，所以 $\mathbb E G_1=1/(2\delta)>0$。但无论抽到了哪个方向，被选函数都在 $z$ 上恒定，任一球平均的梯度都是零。问题是随机方向改变了被抽样的函数，不能在固定该函数以后再按均匀球面作平均。若两处查询用同一份常数损失，差恰好为零，所以 $G_2=0$；这个特例的抵消不能恢复任意后见损失下的公式。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1 解。** 三个投影前的位置依次是 $-1/2,-3/2,-1/4$，所以 $x_2=-1/2,x_3=-3/4,x_4=-1/4$。内积和为
$$
1(0+1/2)+2(-1/2+1/2)-1(-3/4+1/2)=3/4.
$$
初始与最终距离平方分别是 $1/4,1/16$，估计平方和为 $1+4+1=6$。把逐轮投影不等式相加，右边是 $(1/4-1/16)/(2\eta)+(\eta/2)6=27/16$，的确大于等于 $3/4$；若扔掉末端项就变成 $7/4$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2 解。** 对 $\delta$ 求导是 $-A\sqrt T/\delta^2+HT$，而二阶导数为 $2A\sqrt T/\delta^3>0$。唯一无约束极小点是 $\delta_0=\sqrt{A/H}\,T^{-1/4}$。若 $T\ge(4A/(Hr^2))^2$，则 $\delta_0\le r/2$，两项相同，最小值为 $2\sqrt{AH}\,T^{3/4}$；若 $T$ 为正整数，门槛可向上取整再与 $1$ 取最大。低于门槛时目标在整个允许区间上递减，取 $\delta=r/2$，最小值为 $2A\sqrt T/r+HrT/2$。门槛处两种写法相同。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3 解。** 若 $x_t=0$，则两处试探都取值 $\delta$，差为零，故 $g_t=0$、$x_{t+1}=\Pi_{K_\delta}0=0$。归纳得每个中心都是零，但每轮真正记账的平均成本为 $\delta$。固定比较点 $0$ 的成本是零，因此后悔量恰为 $\delta T$。中心早已最优并不能消除试探本身的成本；固定正半径会在这个例子造成线性代价。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4 解。** 条件于轮前信息，$b_t$ 是已确定的数。因为 $\mathbb E[U_t\mid\mathcal F_{t-1}]=0$，减去这个基线不改变估计期望。再用
$$
|f_t(x_t+\delta U_t)-b_t|
\le |f_t(x_t+\delta U_t)-f_t(x_t)|+e_t\le L\delta+e_t.
$$
若 $e_t$ 为给定的确定上界，可取 $Q=d^2\sum_t(L+e_t/\delta)^2$；若用随机轮前上界，则在求和内再取期望。若所有 $e_t\le b\delta$，设 $G=d(L+b)$，取 $\eta=R/(G\sqrt T)$、$\delta=r/(2\sqrt T)$，(13.2) 给 $(RG+L(r+R)/2)\sqrt T$。直接读出 $f_t(x_t)$ 通常需要额外的一次查询，与单点协议不符。这个改进是用一个已知精度的预测值换来的，不是从每轮一次查询自动获得的。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5 解。** 第一轮损失是常数，球平均导数为零；因此 $\xi_1=U_1/\delta$。序列的累计损失为 $1+U_1 z$，在 $[-1,1]$ 上最小点确是 $z_*=-U_1$。于是
$$
\mathbb E(\xi_1z_*)=-1/\delta,\qquad
\mathbb E(\xi_1z)=z\,\mathbb E U_1/\delta=0
$$
对每个确定的 $z$ 成立。定理把估计误差与 $x_t-u$ 的内积条件平均为零，因为 $x_t$ 和固定代表点 $u$ 都是轮前可确定的；$z_*$ 的代表点 $(1-\delta)z_*$ 不满足这一点，第一轮就留下非零项。这里只说明原证明不能照搬，不是一个对自适应环境所有算法的下界。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解答 14.1。** 按概率 $1/2,1/3,1/6$，估计分别是 $(0.4,0,0)$、$(0,2.4,0)$、$(0,0,6)$，其均值逐项为 $(0.2,0.8,1)$。第三项二阶矩为 $6^2/6=6$，均值为 $1$，所以方差 $5$。加权平方的期望等于 $0.2^2+0.8^2+1^2=1.68$；也可分别把三种估计的加权平方乘各自概率再求和得到同一数值。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解答 14.2。** 第一坐标的比值为 $1$，第二为 $2$，第三不计，故 $D(v\Vert\pi)=(\log2)/2$。记 $D=(\log2)/2$，定理给 $D/\eta+\eta B/2$。取两项相等的 $\eta=\sqrt{2D/B}$，得上界 $\sqrt{2DB}=\sqrt{B\log2}$。这是对同一个固定混合在每轮的平均损失，不是事后任选它的两个支撑点。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解答 14.3。** 当损失在 $[0,1]$ 时，每轮平方和不超过 $s$，从而 $\eta=\sqrt{2\log K/(sT)}$ 给 $\sqrt{2sT\log K}$。在 $[0,L]$ 时可以先把所有损失除以 $L$，运行同一算法，再把后悔界乘回 $L$。等价地，直接用原估计与 $\eta=L^{-1}\sqrt{2\log K/(sT)}$，得到 $L\sqrt{2sT\log K}$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解答 14.4。** 长度计划为 $m$ 的阶段用 $\eta_m=\sqrt{2\log K/(Km)}$。即使最后一个阶段未跑满，平方项实际轮数仍不超过 $m$，故对同一个固定方案的阶段界总是 $\sqrt{2Km\log K}$。若阶段编号到 $J$（首段编号零），已有至少 $2^J-1$ 轮在前面，而末段至少走一轮，所以 $2^J\le T$。将各阶段上界相加得
$$
\sqrt{2K\log K}\sum_{j=0}^J2^{j/2}
\le\frac{\sqrt{2KT\log K}}{1-1/\sqrt2}.
$$
每段可与同一方案比较，再在预先固定的整表中选最好者即可。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解答 14.5。** 每次 $J$ 都未被选，因而 $\widehat\ell_J=0$；但两个真实损失都为 $1$，所以 $\ell_J=1$。固定坐标的条件均值等式仍然成立，错误是把一个依赖本次抽签的随机下标放到那个等式中。这例只指出原证明中新比较对象不合法，并不声称所有自适应环境都没有相应的高概率后悔算法。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解答 15.1。** 正向熵是
$$
\frac12\log\frac{1/2}{1/2-\Delta}+\frac12\log\frac{1/2}{1/2+\Delta}
=-\frac12\log(1-4\Delta^2).
$$
由 $-\log(1-x)=\int_0^x(1-u)^{-1}du\le x/(1-x)$，得 $d\le2\Delta^2/(1-4\Delta^2)\le(8/3)\Delta^2$。反向熵是 $(1/2-\Delta)\log(1-2\Delta)+(1/2+\Delta)\log(1+2\Delta)$。比较历史概率比时核仍相消，但现在取期望的分布是 $P_i$，所以 $D(P_i\Vert P_0)=\mathbb E_iN_i\,d(1/2-\Delta\Vert1/2)$，不能再把所有备选的计数按同一个基线相加。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解答 15.2。** 在基线，第一损失为零的概率 $1/2$，故 $\mathbb E_0N_1=1+1/2=3/2$、$\mathbb E_0N_2=1/2$。当第 $1$ 项更好时，第一损失为零的概率 $1/2+\Delta$，所以 $\mathbb E_1N_1=3/2+\Delta$。当第 $2$ 项更好时，第一轮仍选 $1$，其损失分布未变，故 $\mathbb E_2N_2=1/2$。若写 $d=d(1/2\Vert1/2-\Delta)$，两个正向历史相对熵依次是 $3d/2$ 和 $d/2$。不同次数来自看了第一损失后才选择，但概率比相消不要求两个选择在时间上独立。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解答 15.3。** 记录现在包含每轮的整向量和所选下标。算法的选择核仍相消；竞争环境只有向量的第 $i$ 坐标改变，因此每轮贡献相同的熵 $d(1/2\Vert1/2-\Delta)$，无论是否选了 $i$。于是整段熵为 $T$ 乘该值。之前控制 $\sum_i \mathbb E_0N_i=T$ 是因为一轮只能收到一个坐标，现在每个环境中的变化位置都能看到，不能再把每个备选的预算压到平均 $T/K$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解答 15.4。** 用同一链式分解：只有 $I_t\in A$ 时有信息增加，故 $D(P_0\Vert P_A)=d\sum_{i\in A}n_i$，其中 $n_i=\mathbb E_0N_i$、$d=d(1/2\Vert1/2-\Delta)$。均匀的 $m$ 元子集各坐标入选概率均为 $m/K$，因此平均熵为 $d(m/K)\sum_i n_i=(mT/K)d$。与单个较好项相比，维持平均信息量有界的典型选择需要把 $\Delta$ 缩小约 $m^{-1/2}$（当 $mT/K$ 较大时）。这只说明相对熵的尺度，不能直接宣称有同一后悔下界，因为现在选中任一好项都不后悔。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解答 15.5。** 任给分布 $p$，找一个概率最小的 $i$；设其损失为零、其他全为一，得到期望后悔 $1-p_i\ge1-1/K$。均匀选择时，对任意损失向量令 $j$ 为最小项，下式给匹配上界：
$$
\frac1K\sum_i\ell_i-\ell_j
=\frac1K\sum_{i\ne j}(\ell_i-\ell_j)
\le 1-1/K.
$$
故一轮的精确最坏值是 $1-1/K$。这个例子解释了为何普遍下界需要 $\min(T,\sqrt{KT})$ 中的 $T$ 分支，而非无条件把 $\sqrt{KT}$ 放到底。

</div>

## 第十六章

[返回第十六章习题](16_exp_concave_online_newton_and_log_determinant.md#习题)

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** 二阶导数为
$$
\frac{d^2}{dx^2}e^{-\alpha f_y(x)}
=\alpha e^{-\alpha f_y(x)}\bigl(\alpha(x-y)^2-1\bigr).
$$
当 $\alpha\le1$ 时，因 $|x-y|\le1$，乘积始终非正，函数凹。若 $\alpha>1$，取 $y=0$，再取 $1/\sqrt\alpha<x<1$，二阶导数为正，故这次损失已不是 $\alpha$-指数凹。因此最大共同参数为 $1$。在 $x=y$ 处，二阶导数对所有 $\alpha>0$ 都为负，该单点不能约束离预测正确点较远时的曲率。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 两个累积矩阵与第二个逆矩阵分别是
$$
A_1=\begin{pmatrix}2&0\\0&1\end{pmatrix},\qquad
A_2=\begin{pmatrix}3&1\\1&2\end{pmatrix},\qquad
A_2^{-1}=\frac15\begin{pmatrix}2&-1\\-1&3\end{pmatrix}.
$$
于是两个二次型为 $1/2$ 和 $(2-1-1+3)/5=3/5$，和为 $11/10$。两轮行列式比分别是 $2$、$5/2$，因此两个比值的对数加起来是 $\log5$，是所求上界。也可验证白化前的量分别为 $1$ 和 $3/2$，代入 $s/(1+s)$ 得同样二次型。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 写候选点 $(b,0)$，则平方 $A$-距离为 $2(b-1)^2-2(b-1)+2$，最小点 $b=3/2$ 落在允许的区间内。欧氏目标换成 $(b-1)^2+1$，最小点为 $b=1$。取 $u=0$，所求不等式两边分别为 $2(3/2)^2=9/2$ 与 $(1,1)A(1,1)^\top=6$，故成立。投影的差来自 $A$ 非对角的交叉项。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 令 $L_t=\sum_{j=1}^t\xi_j^2$。$A_t$ 沿 $v$ 的特征值是 $\varepsilon+L_t$，在 $v^\perp$ 上都是 $\varepsilon$，故
$$
g_t^\top A_t^{-1}g_t=\frac{\xi_t^2}{\varepsilon+L_t},\qquad
\log\frac{\det A_T}{\det A_0}=\log(1+L_T/\varepsilon).
$$
其他方向没有出现梯度，二次型不取到它们，行列式里的那些 $\varepsilon$ 也以比值形式抵消。所以把同一问题装进更大的空间不会改变这两项。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 对全部 $d$ 个特征值（含零值）应用对数的凹性，得 $\log(\det A_T/\det A_0)\le d\log(1+TG^2/(d\varepsilon))$。又 $\|x_1-u\|\le D$，故代入所给岭得到
$$
R_T(u)\le\frac1{2\gamma}
+\frac{d}{2\gamma}\log\left(1+\frac{TG^2\gamma^2D^2}{d}\right).
$$
岭由 $D,\gamma$ 决定，$\gamma$ 可由已有的 $\alpha,D,G$ 取出，更新式也没有未来轮数。$T$ 只出现在事后写出的上界里；即使没有预告结束时刻，也可以照常产生各轮决策。

</div>

## 第十七章

[返回第十七章习题](17_full_matrix_adagrad_and_effective_gradient_rank.md#习题)

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** $S_1=\operatorname{diag}(4,1)$，$S_2=\operatorname{diag}(4,9)$，所以 $A_1=\operatorname{diag}(2,1)$，$A_2=\operatorname{diag}(2,3)$。两次二次型分别是 $3/2$ 和 $8/3$，和为 $25/6$。累计上界从两次的 $2\operatorname{tr}(A_t-A_{t-1})$ 相消后变成 $2(5-2)=6$，确实大于 $25/6$。分别看两个方向，第二个方向直到第二轮才出现，所以第一轮其尺度仍为初始的 $1$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** $XY$ 的两个非对角项是 $2,1$，$YX$ 的两个是 $1,2$，所以不交换。平方差和逆矩阵是
$$
X^2-Y^2=\begin{pmatrix}9&6\\6&6\end{pmatrix},\qquad
X^{-1}=\frac18\begin{pmatrix}3&-1\\-1&3\end{pmatrix}.
$$
平方差首主子式为 $9$、行列式为 $18$，故正定。式 (17.2) 的两侧分别是 $(27-6-6+18)/8=33/8$ 和 $2(6-3)=6$。不能把 $X^2-Y^2$ 分解成标量式的 $(X-Y)(X+Y)$，因为相乘会多出 $XY-YX$；教材中的迹平方恒等式避免了这一步。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 新梯度为 $Qg_t$，所以逐轮累加给 $S'_t=QS_tQ^\top$，且岭满足 $Q(\delta^2 I)Q^\top=\delta^2I$。正定平方根的唯一性给 $A'_t=Q A_tQ^\top$。若 $x'_t=Qx_t$，新试探点就是旧试探点乘 $Q$；对任意旧候选点 $z\in K$，变换后的平方距离保持 $\|Qz-Qy\|_{A'_t}^2=\|z-y\|_{A_t}^2$。最小点唯一，故新的投影为 $Q$ 乘旧投影，由初始点出发归纳即可。固定各向同性岭自然满足此式；若用一般固定的各向异性岭，只有连它也一并旋转，才能沿用同一证明。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 累积梯度矩阵为 $na^2 vv^\top+nb^2ww^\top$，两个非零特征值就是 $na^2,nb^2$，其余为零。因此差迹为
$$
\sqrt{\delta^2+na^2}+\sqrt{\delta^2+nb^2}-2\delta .
$$
岭趋零时，此式趋于 $\sqrt n(|a|+|b|)$，而秩二的上界为 $\sqrt{2n(a^2+b^2)}$。两侧平方之差为 $n(|a|-|b|)^2$，它为零当且仅当 $|a|=|b|$，这也就是二项 Cauchy–Schwarz 取等时两项相同的条件。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 梯度恒为 $e_1=(1,0)^\top$，$A_t=\operatorname{diag}(\sqrt{1+t},1)$。在这个对角度量下，对横轴上的试探点作球投影，只需把第一坐标裁到 $[-1,1]$：纵坐标改成零会降低平方误差，仍在球内。第一步给 $x_2=(-1/\sqrt2,0)^\top$，第二步试探第一坐标为 $-1/\sqrt2-1/\sqrt3<-1$，得 $x_3=(-1,0)^\top$；随后每轮从该点试探越界，投影仍是该点。相对于每轮损失为 $-1$ 的比较策略，前两轮差为 $1$ 和 $1-1/\sqrt2$，以后为零。因此 $R_T=2-1/\sqrt2$ 对所有 $T\ge2$ 都成立；相比之下，差迹 $\sqrt{1+T}-1$ 继续增长。它只是用以控制各种序列的上界组成项，不是这一序列的实际后悔增长率。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1 解。** 因 $\mathbb E Z=0,\mathbb E Z^2=1$，总体风险为
$$
 F(w)=\tfrac14\mathbb E(w^2-2wZ+Z^2)=\frac{w^2+1}{4}.
$$
在 $[-1,1]$ 上唯一最优点为 $u=0$，风险值 $1/4$。对任何允许的 $w,Z$，有 $|w-Z|\le2$，因此 $0\le f(w,Z)\le1$，且平方函数在参数上凸。损失差的风险期望为 $F(w)-F(0)=w^2/4$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2 解。** 当前选择等于当前样本时，样本损失 $f(Z_t,Z_t)=0$，而 $f(0,Z_t)=1/4$，逐轮损失差恒为 $-1/4$。但 $w_t^2=1$，从独立新样本计算的总体风险是 $F(w_t)=1/2$，风险差为 $1/4$。因此
$$
 \mathbb E f(w_t,Z_t)=0\ne \mathbb E F(w_t)=1/2.
$$
违背的是使用当前样本之前确定 $w_t$ 的条件。即使逐轮后悔非常有利，也不能在这个非法时间顺序下用命题 18.1 控制新样本风险。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3 解。** 此时 $T=100,r_T=5,\eta=1/20$。由定理 18.3，以概率至少 $19/20$，
$$
 F(\bar w_{100})-F(u)\le\frac1{20}+\sqrt{\frac{\log20}{50}} .
$$
命题 18.1 则直接给 $\mathbb E[F(\bar w_{100})-F(u)]\le1/20$。第一项约束一次随机训练之后所得风险差，容许少量失败概率；第二项只约束所有随机训练的平均风险差，不说明单次运行一定达到这个较小界。两者不是同一种概率陈述。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4 解。** 给定一条输出记录，从均匀索引取出的条件风险均值为 $(1+T^{-1}\sum_t w_t^2)/4$；平均点风险为 $(1+\bar w_T^2)/4$。两者相减并用
$$
 \frac1T\sum_t(w_t-\bar w_T)^2=\frac1T\sum_t w_t^2-\bar w_T^2,
$$
即得所求。比如 $T=2,w_1=-1,w_2=1$，则随机索引的风险恒为 $1/2$，平均点是零、风险为 $1/4$，二者之差为 $1/4>0$。因此平均点在凸损失下可能严格改善输出。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5 解。** 定义正文的条件中心差 $Y_t$。因 $a_t$ 是确定非负权重，用引理 18.2 对 $a_tY_t$ 得
$$
 \mathbb E\left[\exp(\theta a_tY_t)\mid\mathcal F_{t-1}\right]
     \le\exp(\theta^2a_t^2/2).
$$
反复条件化并使用 Markov 不等式，$\sum_t a_tY_t$ 的上尾界为 $\exp[-s^2/(2\sum_t a_t^2)]$（令 $\theta=s/\sum_t a_t^2$）。这里分母正，因为至少一个权重为正。令 $s=\sqrt{2\log(1/\eta)\sum_t a_t^2}$，以至少 $1-\eta$ 的概率，
$$
 \sum_t a_t[F(w_t)-F(u)]\le R_a+s .
$$
再用加权 Jensen 不等式，$F(\widetilde w)-F(u)\le A^{-1}\sum_t a_t[F(w_t)-F(u)]$，得到所求。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1 解。** $F$ 在 $[1,2]$ 上严格增大，所以 $u=1$。对任何 $w\in[1,2]$，
$$
 F(w)-F(1)=\frac{w^2-1}2
          =\frac{(w-1)^2}2+(w-1)\ge\frac{(w-1)^2}2 .
$$
但 $F'(1)=1\ne0$，因为该最优点位于可行域边界。这里多出的线性项在允许方向上非负；引理 19.1 利用可行线段和最小性，亦不依赖最优点梯度为零。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2 解。** 在允许区间中，$|\partial f/\partial w|=|w-Z|\le2$，所以可用 $G=2$；区间直径为二。令 $m=\mathbb E Z\in[-1,1]$，则
$$
 F(w)=\tfrac12(w^2-2wm+\mathbb E Z^2),\qquad
 u=m,\qquad F(w)-F(u)=\tfrac12(w-m)^2 .
$$
二阶导数为一，故强凸参数可取一。定理中的指数参数取
$$
 \theta=\min\{1/8,1/16\}=1/16.
$$
因此以概率至少 $1-\eta$，有 $F(\bar w_T)-F(u)\le 2R_T(u)/T+32\log(1/\eta)/T$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3 解。** 由上一题的 $\theta=1/16$，在定理 19.2 的界上用 $R_T(u)\le2(1+\log T)$，得
$$
 F(\bar w_T)-F(u)\le\frac{4(1+\log T)+32\log(1/\eta)}{T}
$$
以至少 $1-\eta$ 的概率成立。对固定 $\eta$，这个上界的阶为 $O((1+\log T)/T)$，比平方根项 $O(T^{-1/2})$ 具有更快的渐近衰减。第十八章的损失范围条件在本例需相应缩放：当前平方损失取值于 $[0,2]$，除以二后可直接使用第十八章，再乘回二；阶数仍是平方根。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4 解。** $\mathbb E Z=0$，故 $u=0$。给定固定 $w$，
$$
 g=f(w,Z)-f(0,Z)=w^2/2-wZ,qquad
 \Delta=F(w)-F(0)=w^2/2.
$$
因此 $\operatorname{Var}(g)=w^2\operatorname{Var}(Z)=w^2=2\Delta$。引理 19.1 用 $G=2,\lambda=1$ 给一般界 $8\Delta$。这里强凸所给的距离平方界恰取等；较粗之处在用整个参数区间上的最大斜率约束样本差的二阶矩，并进一步以二阶矩上界方差，没有利用本例的随机波动只是线性项 $-wZ$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5 解。** 损失在 $[-1,1]$ 上为仿射函数，Lipschitz 常数是 $1/2$，且 $F(w)=1/2$ 恒定。所有点都是最优点，取 $u=0$ 后风险差恒为零。可是样本损失差为 $wZ/2$，均值零、方差 $w^2/4$。例如 $w=1$ 时，左侧方差为 $1/4$，右侧 $C_0(F(w)-F(0))=0$ 对任何有限 $C_0$ 都成立，矛盾。因此单纯的凸性与 Lipschitz 条件并不保证自控制方差。额外的风险曲率或其他能把统计波动与超额风险关联起来的条件确有作用。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 展开过去两轮对应的势函数，
$$
 F_2(\beta)=\varepsilon[1+(g_1+g_2)\beta+g_1g_2\beta^2].
$$
乘 $\beta$ 积分，奇次幂为零，二次矩为 $1/12$，于是 $x_3=\varepsilon(g_1+g_2)/12$。由势递推及 $W_2=\varepsilon(1+g_1g_2/12)$ 得
$$
 W_3=W_2+g_3x_3
 =\varepsilon[1+(g_1g_2+g_1g_3+g_2g_3)/12].
$$
直接展开 $F_3$ 后积分也得到相同结果，因为三次项依旧消失。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** 第一轮决策 $x_1=0$，第二轮决策 $x_2=\varepsilon/12$，第二轮势为 $W_2=\varepsilon(1-1/12)=11\varepsilon/12$。两轮累计反馈 $G_2=0$，因此对每个比较对象 $u$，
$$
 R_2(u)=\varepsilon+uG_2-W_2=\varepsilon/12.
$$
核对线性损失的斜率为 $\ell_1=-1,\ell_2=1$，算法损失为 $0+\varepsilon/12$，比较对象损失为 $-u+u=0$，恰得到该后悔。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** 若所有 $g_t=0$，乘积因子均为一，故每轮在整个参数区间内 $F_t(\beta)=\varepsilon$，混合势 $W_t=\varepsilon$，且由对称性 $x_t=\varepsilon\int_{-1/2}^{1/2}\beta d\beta=0$。此时每个线性损失都为零，所以 $R_T(u)=0$ 对任意 $u$ 成立。也可由势恒等式 $\varepsilon+u\cdot0-\varepsilon=0$ 得到。定理给的是保证上界，不需要在每条特殊序列上与真实后悔相等。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** $r=2$、$\sqrt T=10$，把数值代入 (20.5) 得
$$
 R_{100}(2)\le1+40\max\{1,\sqrt{2\log(1+800e^{1/4})}\}.
$$
其中根式大于一，因此也可简写为 $1+40\sqrt{2\log(1+800e^{1/4})}$。只有初始势 $\varepsilon$ 与反馈尺度需要在运行前约定；第一轮决策由过去的空乘积计算，并未使用 $T$ 或 $u$。这两个量只在事后计算某个比较对象的上界时出现。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 在每轮 $x_t$ 处选次梯度
$$
 \ell_t=\begin{cases}
 a_t,& x_t>b_t,\\
 -a_t,&x_t<b_t,\\
 0,&x_t=b_t .
 \end{cases}
$$
当二者相等时零是允许的次梯度，且 $a_t\in[0,1]$ 保证所有 $\ell_t\in[-1,1]$。将 $g_t=-\ell_t$ 输入标量混合策略。由凸性的次梯度不等式，
$$
 \sum_{t=1}^T(f_t(x_t)-f_t(u))\le\sum_t\ell_t(x_t-u)=R_T(u).
$$
因此对所有 $u\in\mathbb R$，其凸损失后悔由 (20.5) 右端控制。这不要求 $b_t$ 有界，因为实际反馈的次梯度尺度仍有上界一。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 100轮相同反馈给 $G_T=100/10=10$、$V_T=100(1/10)^2=1$，$M_T=1$，所以 $|G_T|>M_T$。二次配方中心 $G_T/(2M_T)=5$ 离开许可参数区间，不能用 (21.2) 的中心论证。应使用单边指数界 (21.3)，得
$$
 W_T\ge\frac\varepsilon4 e^{3\cdot10/16}=\frac\varepsilon4 e^{15/8}.
$$
对应后悔可按定理21.2 用 $B_\varepsilon(|u|)$ 控制。这表明在小但同号的持续反馈中，平方和不一定与线性和相同量级。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** $k$ 对交替的 $1,-1$ 给出 $G_T=0$、$V_T=T=2k$。但势在参数区间上的函数成为
$$
 F_T(\beta)=\varepsilon(1-\beta^2)^k.
$$
对于 $k\ge1$，除了 $\beta=0$ 外都严格小于 $\varepsilon$，故积分 $W_T<\varepsilon$ 且 $W_T>0$。势恒等式给 $R_T(u)=\varepsilon-W_T>0$ 对任意 $u$ 成立，且上界仍为 $\varepsilon$。因此累计反馈抵消只说明各固定比较对象总损失相同，不会消除动态策略已经累积的损失。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 对 $i=2,3$，所有归一化 $g_{t,i}=0$，故 $F_{t,i}(\beta)=\varepsilon_i$、$W_{t,i}=\varepsilon_i$，对称积分给每轮 $x_{t,i}=0$。实际坐标线性反馈恒零，所以无论 $u_i$ 取何值，均有 $\sum_t\ell_{t,i}(x_{t,i}-u_i)=0$。式 (21.6) 使用通用上界，其对应项为
$$
 L_i\varepsilon_i+L_i\max\{A_{\varepsilon_i}(|u_i|,1),B_{\varepsilon_i}(|u_i|)\},
$$
可能严格大于零；对这种完全无反馈坐标，实际可以直接以零取代该上界。通用上界没有要求每个常数在退化序列上取等。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 按 $\varepsilon_i=1/(3L_i)$ 分配，得到 $\varepsilon_1=1/3,\varepsilon_2=1/6,\varepsilon_3=1/12$，且 $\sum_i L_i\varepsilon_i=1$。平方和为 $1,9,0$，故 $M$ 向量为 $(1,9,1)$。因为第二坐标的比较对象为零，式 (21.6) 右侧为
$$
 \begin{aligned}
 1&+\max\{A_{1/3}(2,1),B_{1/3}(2)\}\\
 &+4\max\{A_{1/12}(1,1),B_{1/12}(1)\}.
 \end{aligned}
$$
第二坐标尽管反馈平方和大，也不产生非零比较对象项。第三坐标的实际梯度完全为零，所以还可按21.3以零替代第三坐标的通用线性反馈上界；上式只是按定理统一代入的合法界。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 各 $L_i=1$，取 $\varepsilon_i=\varepsilon/d$ 后基础项为 $\varepsilon$。零比较坐标的两个函数值均为零。对非零坐标，$A_{\varepsilon_i}(r,M)$ 对非负 $r$ 及 $M\ge1$ 均不减，$B_{\varepsilon_i}(r)$ 对 $r$ 不减，这些性质由 (21.4) 各因子非负且不减直接得到。故
$$
 \begin{aligned}
 \sum_t(f_t(x_t)-f_t(u))
 \le\varepsilon+k\max\bigg\{&
 2r\sqrt M\max\left(1,\sqrt{2\log(1+4e^{1/4}rMd/\varepsilon)}\right),\\
 &\frac{32r}{3}\log(1+64rd/(3\varepsilon))\bigg\}.
 \end{aligned}
$$
维数 $d$ 仍在初始势分配造成的对数因子中，不能说整个界与维数完全无关；但显式线性求和只随着非零比较坐标数 $k$ 增长，而不是所有坐标数 $d$。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 最大延迟为 $D=2$，故 $J=D+1=3$。第1至9轮的线程分配依次为 $1,2,3,1,2,3,1,2,3$。同一个线程若在第 $s$ 轮作预测，后一预测为第 $s+3$ 轮，前一梯度最迟在第 $s+2$ 轮结束后收到，在下一预测之前必已可用。因而每个线程的本地序列都有所选梯度先处理、再作下一本地预测的普通投影更新机会。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 共有 $J_0=4$ 条使用的线程。最优共同固定步长为
$$
 \eta=\frac{R\sqrt{J_0}}{G\sqrt T}
     =\frac{2\cdot2}{3\cdot10}=\frac{2}{15}.
$$
代入 (22.2) 得
$$
 \mathcal R_T(u)\le RG\sqrt{4\cdot100}
 =6\cdot20=120.
$$
无延迟时 $J_0=1$，对应步长 $2/(3\cdot10)=1/15$，上界 $RG\sqrt{100}=60$。在这个最大延迟保证下，轮询界比即时反馈的同型上界放大两倍。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 第一轮的反馈在第10轮结束后收到，故 $d_1=9$；其他 $d_t=0$。从第2轮到第10轮预测之前，恰有第一轮梯度仍未收到，其他旧梯度均已收到；第1轮以及第11、12轮预测前，旧未反馈集合为空。因此最大未反馈旧回合数为 $B=1$。按照固定最大延迟轮询，需要 $D+1=10$ 条线程；而自适应线程法第一次使用线程一，第二次预测前它还忙，于是开线程二。之后只要第一条线程尚未收到第一次反馈，第二条线程每轮立即反馈、下一预测前又空闲，可以反复使用。收到第一次反馈后两条都可用，故实际只需两条。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 只有一个块，符号 $\sigma\in\{-1,1\}$ 恒定四轮，所有梯度到第四轮结束才揭示。事后最优固定比较对象为 $u^*=-(R/2)\sigma$，它的总损失为
$$
 4G\sigma u^*=-2RG.
$$
学习者的四个预测都在获得该块符号之前作出，故每轮期望损失为零、总期望损失为零。因此期望后悔精确为 $2RG$。这里符号和 $S$ 的绝对值恒为一，无需使用四阶矩或 Hölder 不等式来下界其期望。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 本地次数分别为一、四、九，若事先知道这些次数，各线程选步长 $\eta_i=R/(G\sqrt{L_i})$，三条线程后悔界相加得到
$$
 RG(\sqrt1+\sqrt4+\sqrt9)=6RG .
$$
总回合数 $T=1+4+9=14$，若共享步长，界为 $RG\sqrt{3\cdot14}=RG\sqrt{42}$，约 $6.481RG$。单独按预知次数选步在该不均匀例中略优。一般由 Cauchy–Schwarz，总有 $\sum_i\sqrt{L_i}\le\sqrt{J_*T}$；当各线程次数完全相同才取等。若未来次数未知，则这些逐线程最优固定步长不能直接事先确定。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 四回合反馈实际到达轮结束时间分别为 $(3,2,4,4)$，所以处理次序为 $(2,1,3,4)$。因 $\pi(t)$ 表示第 $t$ 个梯度在处理序中的编号，故 $\pi=(2,1,3,4)$。每次预测前已处理数为 $j_1=0,j_2=0,j_3=1,j_4=2$，其中第4轮预测之前第一、二轮反馈已处理。于是四个错位计数分别为
$$
 \pi(t)-1-j_t=(1,0,1,1),
$$
总为三。累积重叠数由 (23.2) 计算为 $\min(2,3)+\min(0,2)+\min(1,1)+\min(0,0)=3$。两个结果一致；重叠对具体为 $(1,2),(1,3),(3,4)$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 此处 $d_1=99$，其余均为零。虽然第一反馈在地平线外非常久以后才到，但与第一回合重叠的后续预测只有第2至10轮，因此
$$
 D_T=\min(99,10-1)=9 .
$$
若将 $\overline D=9$ 视为在事前给定的预算（而不是事后调参），取 $\eta=R/(G\sqrt{T+2\overline D})=2/\sqrt{28}=1/\sqrt7$。则后悔上界为
$$
 RG\sqrt{T+2\overline D}=2\sqrt{28}=4\sqrt7 .
$$
若错误地把地平线外的全部等待纳入累积项，则会使用99而非9的延迟预算，得到明显更松的界。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 第1至10轮各有两个后续预测在它们的反馈到达前进行；第11轮只有第12轮属于地平线内的重叠，而第12轮之后没有任何前 $T$ 轮内的预测。因此
$$
 D_T=10\cdot2+1+0=21 .
$$
粗最大延迟上界为 $TD=12\cdot2=24$，比精确地平线内的计数大三。两者的差来自最后两次反馈晚于第12轮结束，它们地平线之外的等待不再造成新的前十二轮预测误差。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** $d_t=0$ 意味着每次梯度在其产生回合的结束后立即处理。在第 $t$ 轮预测前，恰已处理前 $t-1$ 次梯度，因此 $j_t=t-1$；处理顺序就是产生顺序，所以 $\pi(t)=t$。从而 $\pi(t)-1-j_t=0$，预测点 $x_t=y_{t-1}$ 正是这份梯度将用来更新的状态。此时不存在位置错位误差，也有 $D_T=0$，(23.4) 退化为
$$
 \mathcal R_T(u)\le\frac{R^2}{2\eta}+\frac{\eta G^2T}{2},
$$
即普通的即时反馈投影梯度后悔界。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 每块延迟依次为 $3,2,1,0$，所以每块贡献六个重叠回合对，五个块共有 $D_T=5\cdot6=30$。总轮数 $T=20$，累积延迟界为
$$
 RG\sqrt{20+2\cdot30}=RG\sqrt{80}=4RG\sqrt5 .
$$
最大延迟为三，轮询所需线程数四，得到 $RG\sqrt{4\cdot20}=4RG\sqrt5$，与上述界相同。上一章块构造的期望下界为 $RG\sqrt{JT}/(2\sqrt3)=2RG\sqrt{5/3}$。可见该批量延迟情形下两种上界都与最坏情形下界相差仅一个固定常数倍。

</div>

## 第二十四章

[回到本章习题](24_fixed_share_switching_experts_and_path_prior.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

有两次保留原专家和一次切换到指定的不同专家，故先验为 $(1/3)(3/4)^2(1/8)=3/128$。由 (24.3)，和这条路径相比额外的累计对数损失至多 $\log(128/3)$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

真实结果的混合概率为 $(1/3)(7/10)+(2/3)(1/5)=11/30$，更新权重为 $h=(7/11,4/11)$。因两人时切换只会到另一人，下一轮权重第一项是 $(4/5)(7/11)+(1/5)(4/11)=32/55$，第二项为 $23/55$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

令 $m=T-1$，与 $\alpha$ 有关的项为 $-(m-s)\log(1-\alpha)-s\log\alpha$。一阶导数为 $(m-s)/(1-\alpha)-s/\alpha$，在 $s/m$ 为零，二阶导数严格正，所以 $0<s<m$ 时它是唯一最小点。$s=0$ 时目标随 $\alpha$ 递增，下确界在 $\alpha\downarrow0$ 时逼近；$s=m$ 时目标递减，下确界在 $\alpha\uparrow1$ 时逼近。两端情形在题设开区间里都不取到。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

令 $-C/\eta^2+T/8=0$ 得 $\eta=\sqrt{8C/T}$。两项在该点等大，最小上界为 $\sqrt{CT/2}$。如果比较路径事先不知，$C$ 会随其切换次数变化，这只是针对已知 $C$ 的调参公式，并不自动给出同时适应所有未知路径的学习率选择。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

初始先验为 $1/2$，每个从当前专家出发的两条转移（留或换）也都是 $1/2$，所以任一长度 $T$ 的路径概率为 $2^{-T}$。观察后的权重随结果变化，但不管当前是哪个专家，下一轮都均匀选两人，故 $q_{t+1}=(1/2,1/2)$ 总是成立。

</div>

## 第二十五章

[回到本章习题](25_unknown_switch_counts_beta_mixture_and_log_loss_lower_bounds.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

对于 $s=0,\ldots,T-1$，首位有 $N$ 种选法、切换位置有 $\binom{T-1}{s}$ 种选法、每次换人有 $N-1$ 种选法。乘上每条路径在 (25.1) 中的权重，得到 $\Pr(S=s)=1/T$。专家数改变同一切换次数下的路径个数与每条路径的质量，但两个因子正好抵消。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

在 $t=5,s=1$ 时，(25.3) 给切换总概率 $(1+1)/(5+1)=1/3$，保留概率 $2/3$。条件于切换，在其余三人中均匀选，所以转到任何一个指定的其他专家的概率为 $1/9$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

长度三时，$s=0$ 或 $2$ 的指定路径概率都是 $1/[2\cdot3\cdot1]=1/6$，$s=1$ 的指定路径概率是 $1/[2\cdot3\cdot2]=1/12$。所以题中三条路径依次为 $1/6,1/6,1/12$。看递推，第一步选定专家权重 $1/2$，随后第一条边留或换的概率也都是 $1/2$。若刚留过一次，下一步继续保留的概率 $2/3$；若刚换过一次，下一步继续换的概率 $2/3$、保留概率 $1/3$。两人时换到另一人无需再分流，因此乘积与公式一致。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

$K=3\binom42\,2^2=72$。对任一预测器，至少有一串给出 $\log72$ 的下界；所写混合先验对该切换数的逐路径额外损失上界为 $\log72+\log5=\log360$。差是额外的切换次数描述项，而不是每次切换都再付一个 $\log5$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

令 $s=0$，得到 $\log N+\log T$。如果事先只允许固定专家，均匀先验的路径权重就是 $1/N$，唯一余量为 $\log N$。混合先验把总质量平均放到 $T$ 个切换次数上，无切换这一整类只获 $1/T$，所以多出 $\log T$。

</div>


## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

两类为 $s=0,1$。已要求 $e^{-b_0}=3/4$，所以由 (26.4)，$e^{-b_1}\le1/4$，即 $b_1\ge\log4$。边界时分给两类的质量为 $(3/4,1/4)$，各类内部在其所有序列上均匀分配即达到两个余量。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

由 (26.2)，$K_s=3\binom4s 2^s$，依次是 $3,24,72,96,48$（总和 $243=3^5$）。共有五类，推论26.2给最小最大类额外代价 $\log5$。对各类分配 $1/5$ 的概率再在内部均分，就是一个达界的完整序列概率律。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

三个未归一数为 $1,1/4,1/9$，和为 $49/36$，故三类质量为 $(36/49,9/49,4/49)$。零切换余量为 $\log(49/36)<\log3$。但切换两次的余量为 $\log(49/4)>\log3$，说明其代价是把更多概率留给第一类，而不是普遍减少全部类别余量。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

各序列必须至少获得 $e^{-b_{s(x)}}/K_{s(x)}$，对全体序列求和，此组下界恰好总和一，已占满概率预算。如果某序列的损失严格更低，其被分配概率严格大于自己的这个下界；为了保持总和一，必有至少另一项低于其下界，从而违反该序列的损失保证。因此无法单独改善某项而保持其它全部原界。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

零切换类质量至少 $e^{\log(1-\eta)}=1-\eta$。其它每类至少 $e^{-B}$，由概率总和至多一，得 $(T-1)e^{-B}\le\eta$，即 $B\ge\log((T-1)/\eta)$。取等时零切换类质量为 $1-\eta$，其它每类均为 $\eta/(T-1)$，类别内部均匀即可满足各项上界。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

初始该行 $n_i=0$、所有 $n_{ij}=0$，(27.3) 给四项均 $1/4$。加入两次第二位置和一次第四位置后，该行计数为 $(0,2,0,1)$、总数三，因此分布为 $(1,3,1,2)/7$。两次出现的第二位置得到了更高的预测概率，其它位置仍非零。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

转移依次为 $1\to1,1\to2,2\to1,1\to2$，所以计数矩阵为 $\begin{pmatrix}1&2\\1&0\end{pmatrix}$，两行总计为 $3,1$。由 (27.2)，
$$
 \pi_{\rm D}=\frac12\frac{1!2!}{4!}\frac{1!0!}{2!}
             =\frac1{48}.
$$
当前位置为二，用其行计数 $(1,0)$，下一步转向一的概率为 $(1+1)/(1+2)=2/3$，留在二的概率为 $1/3$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

行总数三，由 (27.4)，这一行的描述代价是 $\log\binom52+\log(3!/(2!\cdot1!\cdot0!))=\log10+\log3=\log30$。最优已知行概率为 $(2/3,1/3,0)$，因此路径该行的负对数似然为 $-2\log(2/3)-\log(1/3)=\log(27/4)$。未见第三位置不对似然作贡献。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

转移数为 $2m$，两行各有 $m$ 条转移且全去另一个状态，即计数矩阵 $\begin{pmatrix}0&m\\m&0\end{pmatrix}$。每行的概率积分为 $m!/(m+1)!=1/(m+1)$，所以 $\pi_{\rm D}=1/[2(m+1)^2]$，复杂度为 $\log2+2\log(m+1)$。两行的经验转移都确定，熵为零；剩余增长是未知行概率需要用观测过的路径逐渐定位其转移模式的代价。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

只有一个状态的自转移计数为 $T-1$，其它计数均零。未出现的行在 (27.2) 中每项为一，出现行的因子为 $(N-1)!(T-1)!/(T+N-2)!$。因此
$$
 \pi_{\rm D}=\frac{1}{N\binom{T+N-2}{N-1}},
 \quad C_{\rm D}=\log N+\log\binom{T+N-2}{N-1}.
$$
若 $T=1$，恰为固定专家先验 $1/N$；$T>1$ 时更小，因为该行转移率还是未知参数，先验必须给允许离开该状态的其它路径也留出概率质量。

</div>


## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$R_{\rm int}=2$。各行最大分别为 $2,1,1$，故 $R_{\rm swap}=4$，最优映射为 $\phi(1)=2,\phi(2)=3,\phi(3)=1$。三列的和分别为 $-2,1,0$，所以 $R_{\rm ext}=1$。这里满足两个内部/外部定义都不超过交换后悔，但彼此数值不同。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

记 $a=R_{12},b=R_{21}$。因对角为零，$R_{\rm int}=\max(0,a,b)$。两个固定替换对应的列和为 $b,a$，所以 $R_{\rm ext}=\max(a,b)$，得到所求正部关系。另一方面 $R_{\rm swap}=a^++b^+$，至多 $2\max(0,R_{\rm ext})$，可能仍大于成对后悔。因此要求外后悔的正部每轮平均趋零，和要求成对后悔每轮平均趋零在两标签情形等价。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

平衡条件 $p_1/4=p_2/2$，结合和一得 $p=(2/3,1/3)$，唯一。原混合损失为 $2/3+(1/3)(1/4)=3/4$。第一行的混合损失为 $3/4+(1/4)(1/4)=13/16$，第二行为 $1/2+(1/2)(1/4)=5/8$，加权总损失 $(2/3)(13/16)+(1/3)(5/8)=3/4$，与 (28.5) 一致。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

平方和为 $1/4+1/16+0+9/16=14/16=7/8$，故二阶代价为 $7\eta/64$。若都按区间长度一，则平方和四，相应代价 $\eta/2$。原界恰为后一粗界的 $7/32$。零权重轮本身不给这条行学习者带来损失。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

令 $A=K\log K>0$，上界 $A/\eta+S\eta/8$ 在 $\eta=\sqrt{8A/S}$ 时两项相等，最小值 $2\sqrt{AS/8}=\sqrt{AS/2}$。当 $S=T/K$，该证书为 $\sqrt{T\log K/2}$，且此时 $\eta=K\sqrt{8\log K/T}$。这里把 $S$ 当成给定的确定上界，而不是事后不经论证地修改已使用的学习率。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$(2,-3)$ 时左端零，右端 $4-12+9=1$；$(-2,3)$ 时左端一，右端九；$(2,1)$ 时左右均为九。只有第三组取等。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

$Q=\begin{pmatrix}0&1\\1/3&2/3\end{pmatrix}$。不变条件给 $p_1=p_2/3$，所以 $p=(1/4,3/4)$。流量满足 $3p_1=p_2=3/4$，因此 (29.6) 左端为 $(3/4)(\ell_1-\ell_2)+(3/4)(\ell_2-\ell_1)=0$。该结论与损失坐标取哪一个值无关。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

第一行平方和为 $(1/2)^2[(1/2)^2+1]=5/16$；第二行是 $(1/3)^2[(1/2)^2+(1/2)^2]=1/18$；第三行为 $(1/6)^2[1+(1/2)^2]=5/144$。总和 $45/144+8/144+5/144=58/144=29/72$。而 $2\sum p_i^2=2(1/4+1/9+1/36)=7/9$，故实际余项严格小于最坏界。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

给定任何初始标签，联合分布只在另一方采用同一标签时给正质量。原损失零，替换为其他标签使损失一，所以若替换不同标签，(29.9) 左端等于 $-1/2$；保持标签不变则为零。两方都满足。边缘均为 $(1/2,1/2)$；乘积联合分布在四个结果上各给 $1/4$，不匹配结果共有两个，故任一方期望损失为 $1/2$，而原联合分布损失为零。这说明边缘之积与联合分布所表达的协调信息不同。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

将第一方相应不等式除以 $m=\sum_b\mu(a,b)>0$，条件替换收益 $\sum_b\mu(b\mid a)[L^A(a,b)-L^A(a',b)]$ 不超过 $\epsilon/m$。给定数值为 $0.01/0.02=0.5$。损失本身在 $[0,1]$，也始终给出上界一；所以一般两界可取较小者。这说明不大的未归一违反量并不保证稀少标签对应的条件违反量同样小。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

对 $p=(1/2,1/2)$，列一的混合值为 $(1-1)/2=0$，列二为 $(-1+1)/2=0$，所以任意列混合仍给零，恰落在 $C$ 中。每轮都使用这一分布时，确定性记录及其平均均恒为零，距离为零，优于一般上界。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

同取 $p=(1/2,1/2)$，在纯列一的混合向量为 $(0,0)$，列二也为 $(0,0)$。因此任一 $q$ 的混合向量都是零，条件 (30.2) 成立。确定性模型中每轮向量恒为零，所有 $t$ 的距离均精确为零。若改为抽样纯动作，则单轮向量一般不为零，需要使用条件均方分析而不是直接搬运这一等式。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

取 $q=(1,0)$ 即固定纯列一。任意 $p=(p_1,p_2)$ 给 $G(p,q)=(p_1+2p_2,0)$，其第一坐标在 $[1,2]$，绝不可能等于零，故 (30.2) 失败。逐轮变化的 $p_t$ 也只产生这一线段内的向量，平均向量仍在线段内，距零 Euclidean 距离至少为一。故在该固定混合下无法接近目标。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

负正交体投影按坐标取非正部分，所以 $c=(0,-1)$、$u=x-c=(1,0)$。则 $\langle u,z-c\rangle=z_1$。故 (30.4) 对本轮混合向量的条件只是 $z_1\le0$，第二坐标无直接限制，因为当前平均的第二坐标已位于目标约束一侧。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

由 (30.8)，$\mathbb E[d_t^2]\le4/t$。对 $d_t>0.1$ 使用 Markov 不等式，
$$
 \mathbb P(d_t>0.1)\le\frac{4/t}{0.1^2}=\frac{400}{t}
$$
（并可与一取最小）。要该上界不超过 $0.05$，充分取整数 $t\ge8000$。这保证超过阈值的概率至多所述数值，不是每个样本路径在该时刻都必然满足距离阈值。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

由 (31.2)，
$$
 d_T^2\le\frac4T+\frac2{T^2}\sum_{t=1}^{T-1}3
           =\frac4T+\frac{6(T-1)}{T^2}
           \le\frac{10}{T}.
$$
因此 $d_T\le\sqrt{10/T}$，仍是 $T^{-1/2}$ 阶，包括 $T=1$ 也合法。这说明随时间充分减少的每轮内积误差不改变整体距离幂次。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

将 $M=2$、$\eta_t\le0.01$ 代入 (31.2)，利用 $\sum_{t<T}t=(T-1)T/2$，得到
$$
 d_T^2\le16/T+0.01(T-1)/T .
$$
故 $\limsup_Td_T\le0.1$。固定误差使平方距离界中留有一个可能非零的项；该证书只保证渐近距离至多 $0.1$，不足以证明距离实际趋于零。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

记 $q=(r,1-r)$、$0\le r\le1$。纯动作一、二的混合均值分别为 $(3/2)r-1$、$(3/2)r-1/2$；允许 $p$ 混合便取两者间整个闭区间。这个区间在 $r\in[1/3,2/3]$ 时包含零，距目标为零；在 $r<1/3$ 时距离为 $1/2-(3/2)r$；在 $r>2/3$ 时距离为 $(3/2)r-1$。最大距离在 $r=0,1$ 取 $1/2$，故 $r_*=1/2$。又 $M=1$，定理31.3保证有规则满足 $d_T\le1/2+2/\sqrt T$，而固定端点 $q$ 可使距离始终至少 $1/2$，故最佳渐近半径恰为一半。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

两个遗憾均为正，按正遗憾比例选 $p=(2/3,1/3)$。本轮混合损失为 $2/3\cdot1+1/3\cdot0=2/3$，遗憾向量 $z=(2/3-1,2/3-0)=(-1/3,2/3)$。故
$$
 \langle(R_t)_+,z\rangle=2(-1/3)+1(2/3)=0,
$$
恰为所需半空间内积条件。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

平均正遗憾上界为 $\sqrt{m/T}=4/\sqrt T$。令 $4/\sqrt T\le0.02$，即 $\sqrt T\ge200,T\ge40000$，所以四万轮足以满足这个通用界。坐标负值意味着相对于该固定动作，平均损失反而更小，已经满足遗憾不正的目标约束。故只需控制正部分，即到负正交体的相关距离，不必迫使所有负遗憾也接近零。

</div>
