# 第四十七章　单资源多需求损失网络的递推与临界容量缩放

共享损失网络的乘积平稳律给出了精确结果，但若任务类型和容量较多，直接枚举所有人数向量仍可能耗时。对于只有一种共享资源的情形，可以把所有状态按资源占用总量合并，用一个一维递推计算阻塞率。本章证明这一精确递推及其 Poisson 条件分布解释，再处理提供负载与容量同时增大的临界尺度，说明不同需求大小的阻塞概率如何从同一个局部正态律读出。

## 47.1 以占用总量代替各类人数

沿用[上一章](46_multi_resource_loss_network_product_form_and_blocking.md)的损失网络，其中只有一种资源，容量整数 $C\ge0$。第 $j$ 类需要 $b_j\ge1$ 个资源单位，提供负载为 $\rho_j>0$。可行状态是 $\sum_jb_j n_j\le C$。定义未加容量限制时每个占用量 $u\ge0$ 的权重
$$
 g(u)=\sum_{\substack{n_j\ge0\\\sum_j b_jn_j=u}}
 \prod_j \frac{\rho_j^{n_j}}{n_j!},
$$
约定 $g(u)=0$ 对所有负整数 $u$。则配分函数为 $Z(C)=\sum_{u=0}^C g(u)$。

**定理 47.1（占用权重的一维递推）。** 有 $g(0)=1$，对整数 $u\ge1$，
$$
 u g(u)=\sum_{j=1}^k b_j\rho_j g(u-b_j).
 \tag{47.1}
$$
平稳占用总量等于 $u$ 的概率为 $g(u)/Z(C)$，第 $j$ 类阻塞率为
$$
 B_j=\frac{\sum_{u=\max(0,C-b_j+1)}^C g(u)}{Z(C)}.
 \tag{47.2}
$$

**证明。** 生成函数（作为形式幂级数）为
$$
 \sum_{u\ge0}g(u)z^u=\prod_j\sum_{n\ge0}\frac{\rho_j^n z^{b_jn}}{n!}
 =\exp\left(\sum_j\rho_j z^{b_j}\right).
$$
在形式幂级数中微分并乘 $z$，左侧为 $\sum_uu g(u)z^u$，右侧为原级数乘 $\sum_j b_j\rho_jz^{b_j}$。比较系数得到（47.1），常数项给 $g(0)=1$。平稳占用量概率由（46.1）把相同占用量的状态权重相加。第 $j$ 类阻塞恰当当前占用 $u$ 满足 $u+b_j>C$；对边界占用概率求和给（47.2）。

递推只需按 $u=1,\ldots,C$ 计算，对固定任务类型数 $k$ 采用 $O(kC)$ 次加乘，避免枚举整个 $\mathcal S(C)$。若需求有共同因子，则部分占用量不可到达，相应 $g(u)$ 为零，递推仍然成立。

**例题 47.2（两类共用三个资源单位）。** 取 $C=3,b_1=1,b_2=2,\rho_1=\rho_2=1$，由（47.1）得
$$
 g(0)=1,\quad g(1)=1,\quad g(2)=3/2,\quad g(3)=7/6 .
$$
所以 $Z(3)=14/3$，$B_1=g(3)/Z=1/4$，$B_2=(g(2)+g(3))/Z=4/7$。同样的资源系统中，大需求任务更容易被阻塞；两类阻塞概率差来自边界最后两格与最后一格的区别。

## 47.2 提供负载是独立 Poisson 加权和

令 $N_j$ 独立服从 Poisson$(\rho_j)$，定义提供的总需求
$$
 L=\sum_j b_jN_j.
$$

**命题 47.3（容量条件化与阻塞带）。** 平稳实际占用总量与 $L$ 条件于 $L\le C$ 同分布，且
$$
 B_j=\frac{P(C-b_j<L\le C)}{P(L\le C)} .
 \tag{47.3}
$$

**证明。** 独立 Poisson 概率乘积与（47.1）定义的权重只差公共常数 $e^{-\sum_j\rho_j}$，故 $P(L=u)=e^{-\sum_j\rho_j}g(u)$。在 $L\le C$ 上条件化，使该公共因子抵消，得到定理 47.1 的占用量概率。取阻塞占用带 $C-b_j<L\le C$ 即得（47.3）。

这条式子表明大规模容量问题可以转成独立 Poisson 和在一个阈值下的概率，以及阈值左边有限宽窗口内的概率。后一种需要局部概率质量而不仅是累计分布的中心极限。

## 47.3 临界容量缩放下的局部中心极限

固定正负载参数 $\nu_j>0$ 和正整数需求 $b_j$，先假设 $\gcd(b_1,\ldots,b_k)=1$。令负载随正实规模 $h\to\infty$ 增大为 $\rho_j(h)=h\nu_j$，设
$$
 m=\sum_j b_j\nu_j,\qquad v=\sum_j b_j^2\nu_j>0,\qquad
 C_h=\lfloor hm+\beta\sqrt h\rfloor
$$
其中 $\beta\in\mathbb R$ 固定。定义 $L_h=\sum_j b_jN_{h,j}$、$N_{h,j}\sim\operatorname{Pois}(h\nu_j)$ 相互独立。它的均值 $hm$、方差 $hv$。

**引理 47.4（整数加权 Poisson 和的局部正态极限）。** 在上述最大公因数为一的条件下，对任意整数序列 $u_h$，若 $(u_h-hm)/\sqrt h\to x$，则
$$
 \sqrt h\,P(L_h=u_h)\longrightarrow
 \frac1{\sqrt{2\pi v}}\exp\bigl(-x^2/(2v)\bigr).
 \tag{47.4}
$$
同时 $(L_h-hm)/\sqrt h\Rightarrow\mathcal N(0,v)$。

**证明。** 中心化特征函数为
$$
 \mathbb E e^{it(L_h-hm)/\sqrt h}
 =\exp\left(h\sum_j\nu_j
 [e^{it b_j/\sqrt h}-1-it b_j/\sqrt h]\right).
$$
对每个固定 $t$ 展开指数，括号累计后趋于 $-vt^2/2$，由特征函数连续性定理得中心极限。

局部极限用整数 Fourier 反演（对 $e^{i\theta(L_h-u_h)}$ 积分一周期并取期望，只保留 $L_h=u_h$ 的项）：
$$
 P(L_h=u_h)=\frac1{2\pi}\int_{-\pi}^{\pi}
 \exp\left(h\sum_j\nu_j(e^{ib_j\theta}-1)-iu_h\theta\right)d\theta .
$$
其幅值为 $\exp[-hD(\theta)]$，其中
$$
 D(\theta)=\sum_j\nu_j(1-\cos(b_j\theta)).
$$
正负载和最大公因数为一保证在 $[-\pi,\pi]$ 的非零点 $D$ 严格正：若为零，则每个 $b_j\theta$ 都是 $2\pi$ 的整数倍，整数 Bézout 组合给 $\theta$ 也是 $2\pi$ 整数倍，矛盾。故离开零的任意固定邻域后，积分幅值按 $h$ 指数衰减。零附近 $D(\theta)=v\theta^2/2+O(\theta^4)$，从而可选足够小的固定 $\eta>0$ 使 $D(\theta)\ge v\theta^2/4$ 对 $|\theta|\le\eta$ 成立。

对零邻域的积分作 $t=\sqrt h\,\theta$ 变换，将概率乘 $\sqrt h$。指数可写为
$$
 h\sum_j\nu_j[e^{ib_jt/\sqrt h}-1-ib_jt/\sqrt h]
 -it(u_h-hm)/\sqrt h .
$$
固定 $t$ 时它趋于 $-vt^2/2-itx$，整个幅值受 $e^{-vt^2/4}$ 支配，令积分区间扩张适用支配收敛。远离零的部分乘 $\sqrt h$ 仍趋零，因此
$$
 \sqrt h\,P(L_h=u_h)\to
 \frac1{2\pi}\int_\mathbb R e^{-vt^2/2-itx}\,dt
 =\frac1{\sqrt{2\pi v}}e^{-x^2/(2v)} .
$$
最后一式是正态密度的 Fourier 反演，得到（47.4）。

## 47.4 不同资源需求的阻塞率如何缩放

令 $\varphi,\Phi$ 分别为标准正态密度和累计函数。

**定理 47.5（临界容量下的多需求阻塞率）。** 在（47.3）和（47.4）的模型中，
$$
 \sqrt h\,B_j(h)\longrightarrow
 \frac{b_j}{\sqrt v}\,
 \frac{\varphi(\beta/\sqrt v)}{\Phi(\beta/\sqrt v)} .
 \tag{47.5}
$$

**证明。** 由引理 47.4 的中心极限及 $C_h=hm+\beta\sqrt h+O(1)$，
$$
 P(L_h\le C_h)\longrightarrow\Phi(\beta/\sqrt v)>0 .
$$
分子窗口 $C_h-b_j<L_h\le C_h$ 恰包含 $b_j$ 个整数 $C_h,C_h-1,\ldots,C_h-b_j+1$（对充分大 $h$ 成立，因容量渐大）。这 $b_j$ 个位置各自满足 $(u_h-hm)/\sqrt h\to\beta$。由局部极限，每个质量乘 $\sqrt h$ 都趋于 $\varphi(\beta/\sqrt v)/\sqrt v$。固定 $b_j$ 个相加再除以上面的极限分母，得到（47.5）。

即使最大公因数为 $d>1$，用资源单位改为 $d$，即 $b'_j=b_j/d$、容量 $C'_h=\lfloor C_h/d\rfloor$，每个可行状态及阻塞事件均不改变。此时 $m'=m/d,v'=v/d^2,\beta'=\beta/d$，新需求最大公因数为一；对该模型应用（47.5）后，$b'_j/\sqrt{v'}=b_j/\sqrt v$、$\beta'/\sqrt{v'}=\beta/\sqrt v$，所以原公式不变。

**例题 47.6（需求为一和二的两类任务）。** 取 $b_1=1,b_2=2,\nu_1=\nu_2=1$，则 $m=3,v=5$。在临界容量 $C_h=\lfloor3h\rfloor$ 即 $\beta=0$ 时，
$$
 \sqrt h\,B_1(h)\to\sqrt{\frac2{5\pi}},\qquad
 \sqrt h\,B_2(h)\to2\sqrt{\frac2{5\pi}} .
$$
大需求类型的阻塞概率一阶约为小需求类型的两倍，即使它们提供负载同样大。若增加 $\beta>0$ 的根号容量备用，两类共享的常数因子都下降，具体量由正态密度与左侧累计概率之比给出。

所有 $b_j=1$ 时 $m=v=\sum_j\nu_j$，若以 $\sqrt{hm}$ 作为备用容量尺度，即设置 $\beta=\beta_0\sqrt m$，公式化为 $\sqrt{hm}\,B\to\varphi(\beta_0)/\Phi(\beta_0)$，与单需求资源的 Erlang 损失临界缩放一致。

## 47.5 小结：局部质量而非仅累计概率决定阻塞

把共享资源的可行状态按总占用量合并，配分函数便能由一维系数递推精确计算。平稳占用等价于独立 Poisson 提供需求在容量下条件化；临界容量处，阻塞事件是分布阈值附近有限宽的整数窗口。通过局部中心极限可知，大需求类别具有较宽的阻塞窗口，从而产生按需求大小成比例的首阶阻塞率。这个结论不是对任意多资源几何或一般到达过程的直接推广。

## 习题

[查看本章题解](SOLUTIONS.md#第四十七章)

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 取 $b_1=1,b_2=2,\rho_1=2,\rho_2=1,C=3$。用递推求 $g(0),\ldots,g(3)$、$Z(3)$ 与两种阻塞率。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 若所有类型需求相同 $b_j=1$，写出 $g(u)$ 的显式式子，说明它怎样给出通常单资源单位需求的阻塞率。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 若 $b_1=2,b_2=4,\nu_1=1,\nu_2=1/2$，计算 $m,v$，用需求最大公因数的缩放解释（47.5）在该网络的适用性。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 对例题 47.6，改为 $C_h=\lfloor3h+\sqrt{5h}\rfloor$，写出两个首阶阻塞率系数，它们相对 $\beta=0$ 时的共同变化因子是什么？

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 在定理 47.5 的最大公因数一情形中，证明平稳实际占用总量经中心化、缩放后的弱极限为正态分布 $\mathcal N(0,v)$ 条件于不超过 $\beta$。为什么仅靠这个弱极限还不足以证明（47.5）？

</div>
