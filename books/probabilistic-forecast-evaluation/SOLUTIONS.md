# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 在给定条件下使用命题 1.3。两个报数的损失之差为
$$
L(1/4;r)-L(3/4;r)
=\left(\frac14-r\right)^2-\left(\frac34-r\right)^2
=r-\frac12.
$$
当 $r<1/2$ 时唯一最优的允许报数是 $1/4$；当 $r>1/2$ 时是 $3/4$；当 $r=1/2$ 时两者并列。

不受限时的最小损失是 $r(1-r)$，故最小额外损失为
$$
\min\left\{\left(r-\frac14\right)^2,\left(r-\frac34\right)^2\right\}.
$$
它仅在 $r=1/4$ 或 $r=3/4$ 时为零。并列不违背定义 1.2：严格适当性比较的是所有 $[0,1]$ 内的报数。并列发生在 $r=1/2$，但此时真正的唯一最优报数 $1/2$ 不在允许的两个候选中；两个候选各多损失 $1/16$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 由定义 1.4，
$$
\mu=\frac34\cdot\frac14+\frac14\cdot\frac34=\frac38.
$$
由定义 1.5 和定义 1.6，
$$
\begin{aligned}
U&=\frac38\cdot\frac58=\frac{15}{64},\\
R&=\frac34\left(\frac14-\frac38\right)^2
   +\frac14\left(\frac34-\frac38\right)^2=\frac3{64},\\
C&=\frac34\left(\frac14-\frac14\right)^2
   +\frac14\left(1-\frac34\right)^2=\frac1{64}.
\end{aligned}
$$
第一档报的是真实率，按命题 1.3，条件损失是 $(1/4)(3/4)=3/16$。第二档报 $1$，只在 $Y=0$ 时损失 $1$；这个结局在该档的概率是 $1/4$。直接按权重相加得到
$$
B(P,Y)=\frac34\cdot\frac3{16}+\frac14\cdot\frac14=\frac{13}{64}.
$$
用命题 1.7 计算则为 $15/64-3/64+1/64=13/64$，与直接计算一致。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 两种预报面对同一个总体，所以 $U$ 都是 $\mu(1-\mu)$。由于 $0<\mu<1$，两个档都有正权。原系统中，报 $0$ 的档权重为 $\mu$，真实率为 $1$；报 $1$ 的档权重为 $1-\mu$，真实率为 $0$。两档真实率都是端点，因此由命题 1.7，$R=U$。由定义 1.5，
$$
C=\mu(0-1)^2+(1-\mu)(1-0)^2=1.
$$
所以原系统的总体评分为 $U-R+C=1$。

对调报数并不改变哪一些情形被归在一起，所以新系统仍有 $R=U$。现在每档都报了该档的真实率，$C=0$，总体评分为 $0$。同样的分辨率并不保证报数对准了风险方向。

原系统的平均报数是 $0\cdot\mu+1\cdot(1-\mu)=1-\mu$。当 $\mu=1/2$ 时，这确实等于总体发生率，但两个档都没有报对，且 $C=1$，所以原系统并未校准。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 令 $P$ 在第一类报 $0$，其余三类报 $2/3$；令 $Q$ 在第二类报 $0$，其余三类报 $2/3$。对任一系统，报 $0$ 的档只含一个结局为 $0$ 的类型，权重为 $1/4$；报 $2/3$ 的档含三个等频类型，其中两个的结局为 $1$，故真实率为 $2/3$，权重为 $3/4$。由定义 1.5，两种预报都已校准。

总体发生率为 $1/2$。两种预报的三个分解项均为
$$
U=\frac14,\qquad
R=\frac14\left(0-\frac12\right)^2
  +\frac34\left(\frac23-\frac12\right)^2=\frac1{12},
\qquad C=0.
$$
由命题 1.7，共同评分为 $1/4-1/12=1/6$。可是在第一类，$P$ 报 $0$ 而 $Q$ 报 $2/3$；在第二类则正好相反。两种报数不同的情形共占总体的一半。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** （1）对 $T$ 的每个正权档 $t$，令 $J_t=\{i:f(p_i)=t\}$，并记 $v_t=\sum_{i\in J_t}w_i$。事件 $\{T=t\}$ 是这些旧档的并。由定义 1.4，旧档 $i$ 与事件发生同时出现的概率是 $w_i r_i$，所以
$$
s(t)=\frac{\sum_{i\in J_t}w_i r_i}{v_t},\qquad
\sum_{i\in J_t}w_i(r_i-s(t))=0.
$$
对 $i\in J_t$，把 $r_i-\mu$ 写成 $(r_i-s(t))+(s(t)-\mu)$。平方后按 $w_i$ 相加，交叉项因上面的零和关系消失，得到
$$
\sum_{i\in J_t}w_i(r_i-\mu)^2
=\sum_{i\in J_t}w_i(r_i-s(t))^2+v_t(s(t)-\mu)^2.
$$
再对所有新档求和：按定义 1.6，左边是 $R(P)$，右边最后一项加总为 $R(T)$，其余项就是所求的平方和。由于每个 $w_i>0$，两种分辨率相等当且仅当每个新档合入的旧档都有相同的真实发生率。

（2）对 $Q$，一个正权档 $t$ 恰好由所有满足 $r_i=t$ 的旧档组成。即便有多个这样的旧档，它们的真实率的加权平均仍是 $t$。所以 $Q$ 已校准，并且由（1）的等号条件，$R(Q)=R(P)$。两种预报有相同的 $U$，而 $Q$ 的校准偏差为零。由命题 1.7，
$$
B(P,Y)-B(Q,Y)=\sum_{i=1}^m w_i(p_i-r_i)^2,
$$
恰好是原预报的校准偏差。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 对数规则看的是 $q$ 的正概率支撑。第一份报数在这两个位置上都为正，所以
$$
D_{\mathrm{KL}}(q\Vert p^{(1)})
=\tfrac23\log2+\tfrac13\log(1/2)=\tfrac13\log2.
$$
第三类真实概率与报告概率同为零，根本不在求和范围内。第二份报数却在真概率为 $1/3$ 的第二类报零，故额外损失为 $+\infty$。它给第三类分配了概率，也不能抵消这笔无穷损失。

平方规则的额外损失分别为
$$
\|p^{(1)}-q\|_2^2=2(1/3)^2=\frac29,\qquad
\|p^{(2)}-q\|_2^2=(1/6)^2+(1/3)^2+(1/2)^2=\frac7{18}.
$$
所以两种规则都认为第一份损失较小，但只有对数规则在把可能事件报为不可能时给无穷惩罚。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 直接按定义，对任意报数 $p$ 和真实分布 $q$，
$$
L_{\widetilde S}(p;q)=cL_S(p;q)+\sum_i q_i a_i,\qquad
H_{\widetilde S}(q)=cH_S(q)+\sum_i q_i a_i.
$$
相减得 $d_{\widetilde S}(q,p)=c\,d_S(q,p)$。因 $c>0$，非负性和唯一零点都保持，所以新规则仍严格适当。比较同一总体上的两个预测时，两个期望损失都先乘 $c$ 再加 $\sum_i\Pr(Y=i)a_i$，后者与预报无关，因此排序与并列情况都不变。若更换评估总体，附加项可能跟着真实结局比例改变，不能再视为跨总体通用的平移量。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 若实际分布为 $q$，采用报数 $p$ 得到的期望损失为 $1-q_{j(p)}$。因此想把它降到最低，只需使 $j(p)$ 成为 $q$ 中最大分量的下标；最小值为 $1-\max_i q_i$。$p=q$ 总能做到这一点，真实分布有并列最大值时，选其中任何一个都不改变损失，所以规则适当。

但规则完全不检查最大分量的数值。对题定 $q$，报 $q$ 或报 $(1,0,0)$ 都选第一类，两者期望损失均为 $2/5$，而报数不同。因此它不严格适当；分类判断最可能结果的能力，不能代替概率值本身的评分。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 对任一非零、坐标和为零的方向 $v$，二阶方向导数为
$$
D^2H(p)[v,v]=\alpha(\alpha-1)\sum_j p_j^{\alpha-2}v_j^2<0.
$$
所以沿单纯形内部的任一非平凡线段都严格凹。微分代入得
$$
S_H(p,i)=\sum_j p_j^\alpha
+\alpha\sum_j p_j^{\alpha-1}(\mathbf 1_{\{j=i\}}-p_j)
=(1-\alpha)\sum_j p_j^\alpha+\alpha p_i^{\alpha-1}.
$$
因 $0<\alpha<1$，第一项有界而第二项在 $p_i\downarrow0$ 时趋于 $+\infty$。由内部的切平面构造，这是严格适当损失，但这个计算没有给零概率处的评分定义，也不需要援用那里的微分。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** $\bar q=(1/2,1/2)$，记
$$
h=-\tfrac34\log(3/4)-\tfrac14\log(1/4)
=\log4-\tfrac34\log3.
$$
两档熵均为 $h$。虽然两档的真实概率向量不同，但常数报告 $\bar q$ 在两档都损失 $\log2$，所以两档相对于 $\bar q$ 的散度都为 $\log2-h$。失校准只出现在第一档。式 (2.4) 的三个量（第二项以正的“分辨率”数值列出）因此为
$$
U=\log2,\qquad R=\log2-h,\qquad C=\tfrac12(\log2-h).
$$
总损失 $U-R+C=\frac12(\log2+h)$，也可从第一档的 $\log2$ 与第二档的 $h$ 直接平均。两档改报各自真实分布后，平均损失变成 $h$，节省 $\tfrac12(\log2-h)$，正是原来的失校准代价。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 令 $d=b-a>0$。从 $F$ 独立抽两次，只有两次抽到不同值时距离才为 $d$，而该事件概率为 $1/2$。因此
$$
\operatorname{CRPS}(F,y)=\tfrac12(|a-y|+|b-y|)-\tfrac d4
=\operatorname{dist}(y,[a,b])+\tfrac d4.
$$
点预报的评分为 $|y-(a+b)/2|$。区间外，点预报评分为 $\operatorname{dist}(y,[a,b])+d/2$，高于分布预报；区间内，分布预报固定得 $d/4$，而点预报在离中点不到 $d/4$ 的地方更低。严格适当性说的是平均，不是对每个实现都最好。若真分布为 $F$，结果必是两个端点，故分布预报平均得 $d/4$，点预报平均得 $d/2$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 当 $y<0$，区间 $[y,0)$ 的积分核为 $1$，再加 $[0,1]$ 上的 $(1-z)^2$，得 $-y+1/3$。当 $0\le y\le1$，
$$
\operatorname{CRPS}(F,y)=\int_0^y z^2\,dz+\int_y^1(1-z)^2\,dz
=\frac{y^3+(1-y)^3}{3}=y^2-y+\frac13.
$$
当 $y>1$，$[0,1]$ 上的 $z^2$ 积分为 $1/3$，$[1,y)$ 另加 $y-1$，得 $y-2/3$。两处分段边界的值一致。

真实 $Y$ 在 $[0,1]$ 内均匀，平均损失为 $\int_0^1(y^2-y+1/3)\,dy=1/6$。点预报 $\delta_{1/2}$ 的损失为 $|Y-1/2|$，其期望是 $2\int_0^{1/2}(1/2-y)\,dy=1/4$。报出完整的均匀分布在这个真实模型下少损失 $1/12$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 普通 PIT 在 $Y=0$ 时为 $F(0)=1/3$，在 $Y=2$ 时为 $F(2)=1$，故分别以概率 $1/3,2/3$ 集中于两个点。随机化后，在第一种结局下
$$
Z=0+V/3\sim\operatorname{Unif}(0,1/3),
$$
在第二种结局下
$$
Z=1/3+(2/3)V\sim\operatorname{Unif}(1/3,1).
$$
对应条件密度分别为 $3$ 与 $3/2$，乘各自权重 $1/3,2/3$ 后，在所在区间的密度都为 $1$。两区间几乎处处覆盖 $(0,1)$，所以混合结果是标准均匀分布。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 甲档报 $F_A(z)=z$（$0\le z\le1$），真实分布函数 $G_A$ 在 $[0,1/2]$ 上为 $2z$，在 $[1/2,1]$ 上为 $1$。两者在 $[0,1]$ 外相同。式 (3.3) 给出额外损失
$$
\int_0^{1/2}(z-2z)^2\,dz+\int_{1/2}^1(z-1)^2\,dz
=\frac1{24}+\frac1{24}=\frac1{12}.
$$
对乙档，换坐标 $u=z-1$，预报在 $[0,1]$ 上仍是 $u$，实际分布函数在 $[0,1/2]$ 为 $0$、在 $[1/2,1]$ 为 $2u-1$。差的平方分别为 $u^2$ 和 $(1-u)^2$，积分同为 $1/12$。所以真实类型等权混在一起后，期望额外损失仍是 $1/12$。PIT 的两个半区间密度误差可以相消，但 CRPS 的两项是各档上的平方差，不能相消。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 由式 (3.5)，$u\le F(z)$ 恰当且仅当 $Q_F(u)\le z$。因此
$$
F(z)^2=2\int_0^1 u\,\mathbf 1_{\{Q_F(u)\le z\}}\,du,\qquad
(1-F(z))^2=2\int_0^1 (1-u)\,\mathbf 1_{\{Q_F(u)>z\}}\,du.
$$
在式 (3.1) 中，$z<y$ 时被积函数是 $F(z)^2$，$z\ge y$ 时为 $(1-F(z))^2$。对前半段，用 Tonelli 交换积分后，满足 $Q_F(u)\le z<y$ 的 $z$ 区间长度是 $(y-Q_F(u))_+$，其中 $a_+=\max(a,0)$。对后半段，满足 $y\le z<Q_F(u)$ 的长度是 $(Q_F(u)-y)_+$。所以两段相加等于
$$
2\int_0^1\bigl[u(y-Q_F(u))_++(1-u)(Q_F(u)-y)_+\bigr]\,du
=2\int_0^1\rho_u(y-Q_F(u))\,du.
$$
左右端点是否纳入，在 $z$ 积分里只影响零测集。Tonelli 适用是因为两个被积函数非负；有限性已经由定理 3.2 给出。这一证明只需广义分位数与式 (3.5)，分布的原子和平坦区间都不造成问题。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解**

当 $Y=1$，$(A,B)=(1/16,9/16)$；当 $Y=0$，$(A,B)=(9/16,1/16)$。两种情况各有概率 $1/2$，故两法期望都为 $5/16$。差 $D$ 在两种情况依次为 $-1/2,1/2$，均值为零，方差为 $1/4$。两项损失各自距均值都是 $1/4$，且中心化后符号相反，故
$$
\operatorname{Var}(A)=\operatorname{Var}(B)=1/16,\qquad
\operatorname{Cov}(A,B)=-1/16.
$$
真实的样本均值差方差为 $1/(4n)$，忽略配对会算成 $(1/16+1/16)/n=1/(8n)$，只有真实方差的一半。两个预报随同一个结局往相反方向波动，减法不会抵消这种波动。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解**

记 $p=P^A,q=P^B$，$t=|p-q|$。平方差分解为
$$
|D|=t|p+q-2y|.
$$
$p,q\in[0,1]$ 意味着 $t\le p+q\le 2-t$。若 $y=0$，第二因子是 $p+q\le2-t$；若 $y=1$，它是 $2-p-q\le2-t$。故 $|D|\le t(2-t)\le\delta(2-\delta)$，最后一步用到了函数 $t(2-t)$ 在 $[0,1]$ 上不减。令 $p=1,q=1-\delta,y=0$，则 $D=1-(1-\delta)^2=\delta(2-\delta)$，界能取到。

新差值范围是 $[-\delta(2-\delta),\delta(2-\delta)]$。定理 4.4 的半宽与区间长度成正比，故 $\delta=1/4$ 时，半宽变为先前的 $(1/4)(7/4)=7/16$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解**

代入 $\alpha=0.05$，定理 4.4 的半宽为 $(b-a)\sqrt{\log40/(2n)}$。要求它不超过 $1/40$，等价于
$$
n\ge 800(b-a)^2\log40.
$$
若只知 $[-1,1]$，则 $b-a=2$，所求的最小整数为 $\lceil 3200\log40\rceil=11805$。若能保证 $\delta=1/4$，练习 4.2 给出 $b-a=7/8$，故变为 $\lceil 800(7/8)^2\log40\rceil=\lceil(1225/2)\log40\rceil=2260$。两种计算使用的是事前给定的差值范围；不能拿验证集上碰巧出现的差值宽度替代。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解**

每次实际结局都是 $1$，故两项对数损失分别是 $-\log e^{-X}=X$ 和 $-\log1=0$，差 $D=X$。有
$$
\mu=c\sum_{k=1}^{\infty}\frac1{k^2}<\infty,\qquad
\mathbb E[D^2]=c\sum_{k=1}^{\infty}\frac1k=+\infty.
$$
差值无统一的有限上下界，不能套定理 4.4；方差也不是有限的，命题 4.5 的标准误和正态区间没有所需保证。但 $\mathbb E|D|<\infty$，所以独立同分布样本的均值仍由强大数定律几乎处处收敛到 $\mu$。一致性没有给出本章所用的 $\sqrt n$ 误差标度。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解**

设 $\bar D_{n,j}$ 和 $\mu_j$ 为候选 $j$ 对基准的平均差与目标差，$j=1,\ldots,K$。把每个区间的未覆盖概率上界设成 $\alpha/K$，定理 4.4 给出的半宽为
$$
r=(b-a)\sqrt{\frac{\log(2K/\alpha)}{2n}}.
$$
令 $I_j=[\bar D_{n,j}-r,\bar D_{n,j}+r]$。由并集界，
$\Pr(\text{至少一个 }\mu_j\notin I_j)\le\sum_j\Pr(\mu_j\notin I_j)\le\alpha$。
在所有区间同时覆盖的事件上，任何由这些观察结果选出的下标 $J$ 都满足 $\mu_J\in I_J$。于是所选区间的未覆盖事件包含在至少一个区间未覆盖的事件中，概率至多 $\alpha$。并集界不需要各候选独立；需要的是每个候选自己的跨案例条件仍足以使用定理 4.4，并且候选集合在验证前确定。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解**

整体平移保持独立同分布创新的联合律，因而序列严格平稳。任意两组窗口指标如果相隔至少 $h$，使用的创新没有交集，所以序列是 $(h-1)$ 依赖的。时点 $0,k$ 的窗口共有 $\max(h-k,0)$ 个创新，其中每一个对协方差分别贡献 $\tau^2/h^2$；两处使用不同创新的交叉项均为零。于是
$$
\gamma_k=\frac{\tau^2}{h^2}\max(h-k,0),\qquad
\sigma_\star^2=\frac{\tau^2}{h^2}\left[h+2\sum_{k=1}^{h-1}(h-k)\right]=\tau^2.
$$
对 $n\ge h$，用命题 5.2 与恒等式
$\sum_{k=1}^{h-1}k(h-k)=h(h^2-1)/6$
可得
$$
n\operatorname{Var}(\bar D_n)=\tau^2\left[1-\frac{h^2-1}{3hn}\right].
$$
恒等式来自 $h\sum_{k=1}^{h-1}k-\sum_{k=1}^{h-1}k^2$，代入一阶、二阶求和公式即可。单期方差为 $\tau^2/h$，若用它代替真正的长程方差，渐近方差会乘上 $1/h$。$h=1$ 时窗口不重叠，两者相同。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解**

创新序列平移不变，而每个 $D_t$ 都由两期创新以同一个公式得到，故严格平稳。时点集合相隔超过 $1$ 时，依赖的创新不相交，所以是 $1$ 依赖的。由独立性和 $\mathbb E\varepsilon_t=0$，$\mathbb E D_t=0$，并且
$$
\gamma_0=\mathbb E(1+\varepsilon_{t-1})^2=2,\qquad
\gamma_1=\mathbb E[\varepsilon_t(1+\varepsilon_{t-1})\varepsilon_{t+1}(1+\varepsilon_t)]=0.
$$
后一式由独立的 $\varepsilon_{t+1}$ 均值为零得到。但 $D_t=2$ 强制 $\varepsilon_t=1$，于是 $D_{t+1}=2\varepsilon_{t+1}\ne0$。所以 $\Pr(D_{t+1}=0\mid D_t=2)=0$，而 $\Pr(D_{t+1}=0)=1/2$；它们不独立。长程方差是 $2+2\gamma_1=2$，在这例中恰与单期方差相同。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解**

仍令 $k_n=\lfloor n/(b_n+m)\rfloor$。因 $b_n\to\infty$，有 $m/(b_n+m)\to0$；因 $b_n=o(\sqrt n)$，有 $(b_n+m)/n\to0$，故 $k_n b_n/n\to1$。各块相隔超过 $m$ 仍相互独立。用命题 5.2 计算长度为 $b_n$ 的块的方差，再乘 $k_n$，得到 $s_n^2/n\to\sigma_\star^2$。又因为 $s_n/\sqrt n$ 趋于正数，且绝对值上界 $Mb_n/s_n\to0$，每个固定阈值对应的 Lindeberg 项最终都是零。

遗漏指标不超过 $k_n m+(b_n+m)$，除以 $n$ 后趋于零。每个遗漏指标只与至多左右各 $m$ 个指标有非零协方差，故遗漏和的方差除以 $n$ 趋于零。在这些界下，分块证明不变。

若取 $b_n=\lfloor\sqrt n\rfloor$，总方差和遗漏和的估计仍成立，但 $Mb_n/s_n$ 不再趋于零，这个确定性上界不能保证对任意小的固定阈值，Lindeberg 项最终都消失。不能从这一点推出 Lindeberg 条件其实不成立，更不能否定原定理：原定理可照常使用较短的 $\lfloor n^{1/3}\rfloor$ 块，由此证明同一个全样本均值的极限。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解**

三项平均为零，所以
$$
\widehat\gamma_0=(1+4+1)/3=2,\qquad
\widehat\gamma_1=(-2-2)/3=-4/3,\qquad
\widehat v_3=2-8/3=-2/3.
$$
取 $D_t$ 独立同分布，$1,-2$ 的概率分别为 $2/3,1/3$。它有界、严格平稳，且满足 $m=1$ 的相依上限（事实上 $m=0$ 已足够）。均值为零，单期方差为 $2$，所有非零滞后的协方差为零，故 $\sigma_\star^2=2$。题设数据的概率为 $(2/3)(1/3)(2/3)=4/27$，确实可能出现。命题 5.5 只保证依概率一致：对任意固定的正误差容许值，超差的概率在增大样本时趋于零。它不保证任意三项样本的估计非负；在这个具体样本上，$\widehat v_3/3<0$，不能开平方得到实数标准误。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解**

奇数项的创新对 $(\varepsilon_{2j-1},\varepsilon_{2j-2})$ 彼此不重叠，故按创新的独立与同分布，$D_1,D_3,\ldots,D_{2n-1}$ 也是独立同分布的。这 $n$ 项均值的方差是 $(1+\theta^2)\tau^2/n$。按命题 5.2，全 $2n$ 项的均值方差为
$$
\frac{\tau^2}{2n}\left[(1+\theta^2)+2\left(1-\frac1{2n}\right)\theta\right].
$$
用共同的 $2n$ 倍方差尺度，以稀疏取样减去全样本，得到
$$
\tau^2\bigl[(1-\theta)^2+\theta/n\bigr]
\ \longrightarrow\ \tau^2(1-\theta)^2.
$$
因为 $\tau^2>0$，两个极限恰在 $\theta=1$ 时相等。此时有限样本的差仍为 $\tau^2/n>0$。当 $\theta=-1$，全样本能利用相邻项相消，长程方差为零，而稀疏取样的极限方差为 $4\tau^2$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 样本均值为零。三个样本协方差是 $\widehat\gamma_0=(1+4+1)/3=2$，$\widehat\gamma_1=(-2-2)/3=-4/3$，$\widehat\gamma_2=1/3$。所以不加权的固定滞后一直接和是 $2-8/3=-2/3$，而两窗的估计分别为
$$
\widehat v_{3,2}=2+\widehat\gamma_1=\tfrac23,\qquad
\widehat v_{3,3}=2+\tfrac43\widehat\gamma_1+\tfrac23\widehat\gamma_2=\tfrac49.
$$
平方和方法中，长度二的补零段和是 $(1,-1,-1,1)$，长度三的是 $(1,-1,0,-1,1)$。两次的平方和都是 $4$，分别除以 $3\cdot2$ 和 $3\cdot3$ 就得到同样的正值。相同数据的方差估计符号差异来自权重，而非均值中心化。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 只有 $\gamma_0=(1+\theta^2)\tau^2$、$\gamma_1=\theta\tau^2$ 可能非零。由式（6.3），$\gamma_1$ 在期望中乘 $(1-1/b)(1-1/n)$，而真实长程方差中的权重是 $1$。所以
$$
\mathbb E\widetilde v_{n,b}-\sigma_\star^2
=-2\theta\tau^2\left(\frac1b+\frac1n-\frac1{bn}\right).
$$
括号为正，所以正相关时这部分偏差为负，负相关时为正。当 $\theta=-1$，真实 $\sigma_\star^2=0$，上一章还表明 $\bar D_n-\mu=(\varepsilon_n-\varepsilon_0)/n$。尽管有限的 Bartlett 估计可以为正，不能把它视为趋于正的标准化因子；定理 6.3 的普通正态比值结论明确要求正长程方差。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 只要两组指标的所有交叉距离都大于 $m$，两个乘积便独立。对固定 $t$，可能相依的 $s$ 必须使 $s-t$ 落在以 $0,k,-\ell,k-\ell$ 为中心、半径为 $m$ 的某个整数区间。这是分别比较 $(t,s),(t+k,s),(t,s+\ell),(t+k,s+\ell)$ 得到的。所以每行最多有 $4(2m+1)$ 个候选。每个协方差绝对值至多为 $M^4$；计数之后，除以两个平均数的归一化因子 $n^2$，得
$$
|\operatorname{Cov}(\widetilde\gamma_k,\widetilde\gamma_\ell)|
\le\frac{4(2m+1)M^4}{n}.
$$
这只是绝对值的上界，且有限样本时它允许非零。两个估计量使用同一批 $Y_t$，一般会依赖；即使某种对称模型中的协方差碰巧为零，也仍不能从不相关推出独立。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** $\gamma_0=2\tau^2$、$\gamma_1=\tau^2$，真实的 $\sigma_\star^2=4\tau^2$。$b=1$ 时估计量就是 $\widehat\gamma_0$，由第五章的固定滞后一致性趋于 $2\tau^2$。因此用该估计作归一化，$\sqrt n(\bar D_n-\mu)/\sqrt{\widehat\gamma_0}$ 的极限分布是 $N(0,2)$，非 $N(0,1)$。双侧覆盖事件的极限概率是
$$
2\Phi(z/\sqrt2)-1<2\Phi(z)-1=1-\alpha,
$$
因为 $0<\alpha<1$ 时 $z=z_{1-\alpha/2}>0$，而 $\Phi$ 严格增加。错误不在于方差估计可能为负，而在于它估计了单期方差，漏掉了真实相关项。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 当 $b=n$，补零窗口的左端不完整项分别是前缀和 $S_j$（$1\le j\le n-1$），右端不完整项是相应的后缀和 $-S_j$，完整段和是零。式（6.2）给 $\widehat v_{n,n}=2n^{-2}\sum_{j=1}^{n-1}S_j^2$。令 $U_j=\sum_{t=1}^j(D_t-\mu)$，则 $S_j=U_j-(j/n)U_n$。由独立性，$\operatorname{Cov}(U_j,U_n)=j\tau^2$，因而
$$
\mathbb E S_j^2=\tau^2(j-j^2/n),\qquad
\mathbb E\widehat v_{n,n}
=\frac{2\tau^2}{n^2}\sum_{j=1}^{n-1}(j-j^2/n)
=\frac{\tau^2}{3}(1-n^{-2}).
$$
若非负的 $\widehat v_{n,n}$ 依概率收敛到 $\tau^2$，则对任意 $\epsilon\in(0,\tau^2)$，期望至少为 $(\tau^2-\epsilon)\mathbb P(\widehat v_{n,n}\ge\tau^2-\epsilon)$，下极限至少为 $\tau^2-\epsilon$。令 $\epsilon\downarrow0$，这与期望极限 $\tau^2/3$ 矛盾。这里不需要将依概率收敛误当作期望收敛。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 原均值为 $2$，中心化得 $(-1,1,0,0)$。循环长度二块的和按起点次序是 $(0,1,0,-1)$，所以 $v^\circ_{4,2}=2/(4\cdot2)=1/4$。两次独立地抽这些值再相加除以 $2$，得到 $Z_4^*=-1,-1/2,0,1/2,1$ 的概率依次为 $1/16,4/16,6/16,4/16,1/16$。对称性给均值为零，二阶矩为 $2(1/16+(1/2)^2\cdot4/16)=1/4$，与式（7.1）一致。原尺度的伪样本均值为 $2+Z_4^*/2$，其条件方差是 $1/16$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 在 $b=2$ 时，补零比循环多了单项端窗 $X_1$ 和 $X_n$，循环则多了一个跨尾段和 $X_n+X_1$。其余窗口一样。因此两者差为
$$
\frac{(X_n+X_1)^2-X_n^2-X_1^2}{2n}=\frac{X_1X_n}{n}.
$$
取 $(1,-2,1)$，首尾同号则差为 $1/3>0$；取 $(1,0,-1)$，首尾异号则差为 $-1/3<0$。这个结果只说明两种边界处理在固定窗长、观测有界时的差异趋零。若 $b=2$ 固定，$\widehat v_{n,2}$ 在有限依赖下趋于 $\gamma_0+\gamma_1$，并非必等于 $\gamma_0+2\sum_{j=1}^m\gamma_j$，循环方案也不能因此自动一致。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 真实 $\gamma_0=2\tau^2$、$\gamma_1=\tau^2$，所以 $\sigma_\star^2=4\tau^2$。当 $b=1$，逐个中心观测独立重抽，$N=n$，式（7.1）给 $N\operatorname{Var}^*(\bar D_N^*)=\widehat\gamma_0\to2\tau^2$（依概率），只剩单期方差。当 $b=n$，每个候选块都是原序列的一次循环移位，均值完全相同，故 $N\operatorname{Var}^*(\bar D_N^*)=0$ 恒成立。前者把有用关联打散了，后者又让任何重新抽取都不能改变总和；二者都没有近似真实的长程方差。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 以 $Z_n^*/\sqrt{v^\circ_{n,b}}$ 为标准化和，一个块的贡献因 $|B_i|\le2Mb$，绝对值至多是
$$
\frac{2Mb}{\sqrt{N}\sqrt{v^\circ_{n,b}}}.
$$
在条件方差趋于正数的样本路径上，$\sqrt{v^\circ_{n,b}}$ 终会有一个正的下界；$N/n\to1$ 且 $b/\sqrt n=O(n^{-1/6})$，所以这个确定性最大界趋零。对任意固定截断阈值，最终没有标准化块会超过它，故 Lindeberg 截尾和为零。若观测不有界，连 $|B_i|\le2Mb$ 中统一而固定的 $M$ 都没有；不能再仅凭块长推断极端块的贡献可以忽略。此时可能可用矩条件和尾概率估计来另证 Lindeberg，但本证明没有给出这样的结论。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 在同一抽取块内，两位置的中心观测可写成 $X_{I+j},X_{I+j+k}$。因为 $I$ 在全部起点均匀，循环平移 $j$ 不改变索引分布；两变量条件均值都为零，乘积的条件均值就是 $\widehat\gamma_k^\circ$。在不同块时使用独立的起点，条件协方差为零。一个块和的条件方差因此为
$$
b\widehat\gamma_0^\circ+2\sum_{k=1}^{b-1}(b-k)\widehat\gamma_k^\circ ,
$$
按式（7.1）除以 $b$ 便得到 $v^\circ_{n,b}=\widehat\gamma_0^\circ+2\sum_{k=1}^{b-1}(1-k/b)\widehat\gamma_k^\circ$。与普通协方差相比，额外项恰是 $n^{-1}\sum_{i=n-k+1}^{n} X_iX_{i+k-n}$，在本章有界条件下绝对值不超过 $4M^2k/n$，固定 $k$ 时趋于零。若 $k$ 随块长增加，就应控制这些差异加权后的总和；不能只用每个固定 $k$ 的极限来替代那一步。

</div>
