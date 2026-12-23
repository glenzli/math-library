# 第十五章　两个平均数并列时，重抽能认出同一处折角吗

比较两条生产线的平均读数时，常想报告“最高的总体平均”。若一条线稳居第一，估计最高平均和估计这条线的均值是同一件事；若两条线原本并列，再微小的取样误差也足以决定谁在样本里胜出。本章先算清并列时最高平均的极限，再核对普通重抽样所用的中心。在这个例子里，重抽本身连两条平均数的联合波动都估对了，最后的区间却仍可能算错。问题在取最大值这一步：重抽每次都站在样本挑出的新中心上，而这个中心离总体的折角，恰好没有远到可以忘掉。

## 15.1　先找出可能赢的坐标

固定 $d$，取独立同分布的有界实向量 $X_1,\ldots,X_n\in\mathbb R^d$，记 $\mu=\mathbb E X_1$、$\Sigma=\operatorname{Cov}(X_1)$、$\widehat\mu_n=\overline X_n$。令
$$
m(u)=\max_{1\le j\le d}u_j,\qquad
A=\{j:\mu_j=m(\mu)\},\qquad g_A(h)=\max_{j\in A}h_j .
$$
$A$ 称为最高均值处的活动集。若 $A$ 不是全部坐标，令 $\Delta=\min_{j\notin A}(m(\mu)-\mu_j)>0$；若全都并列，就无需设最小间隙。最大值函数对 $\|\cdot\|_\infty$ 是 $1$-Lipschitz 的。

**命题 15.1（最大值在小邻域中的精确变化）。** 若 $\|h\|_\infty<\Delta/2$，或所有坐标都在 $A$，则
$$
m(\mu+h)-m(\mu)=g_A(h).
\tag{15.1}
$$
于是 $Z_n=\sqrt n(\widehat\mu_n-\mu)\Rightarrow Z\sim N(0,\Sigma)$ 时，
$$
T_n=\sqrt n\{m(\widehat\mu_n)-m(\mu)\}\Rightarrow g_A(Z).
\tag{15.2}
$$

**证明。** 任何非活动坐标扰动后的值至多为 $m(\mu)-\Delta+\|h\|_\infty$，任何活动坐标至少为 $m(\mu)-\|h\|_\infty$，所以前者不能越过后者。最大值只须在 $A$ 中取，即是 (15.1)。若 $A$ 是全部，(15.1) 对所有 $h$ 成立。样本均值一致，故以趋于一的概率可取 $h=\widehat\mu_n-\mu$ 使用精确公式。乘 $\sqrt n$，由 $g_A$ 的连续性得到 (15.2)。

这里的方向导数是 $g_A$：当正的步长 $s\downarrow0$、方向 $h_s\to h$ 时，$(m(\mu+s h_s)-m(\mu))/s\to g_A(h)$。这不要求 $g_A$ 是线性的。只有一个活动坐标时，它就是一个坐标投影；两个或以上并列时，一般不是。例如并列的两坐标上，方向 $e_1,e_2$ 各给导数一，方向 $e_1+e_2$ 却只给一。

## 15.2　重抽数据估对了联合误差，为什么仍不够

给定样本，从它有放回地抽 $n$ 次，记重抽均值 $\widehat\mu_n^*$，其中心化向量为 $W_n^*=\sqrt n(\widehat\mu_n^*-\widehat\mu_n)$。以 $*$ 表示只对重抽的条件概率或期望。由[第五章](05_empirical_bootstrap_and_conditional_clt.md)的条件中心极限定理，$W_n^*$ 的条件律趋于 $N(0,\Sigma)$。这里用有界 Lipschitz 距离写成
$$
d_{\rm BL}\bigl(\mathcal L^*(W_n^*),\mathcal L(Z)\bigr)\xrightarrow{\mathbb P}0,
$$
其中比较 $\|\phi\|_\infty\le1$ 且 Lipschitz 常数至多一的测试函数的期望，向量距离可用 $\|\cdot\|_\infty$。普通重抽估计的是
$$
T_n^*=\sqrt n\{m(\widehat\mu_n^*)-m(\widehat\mu_n)\}.
$$
哪怕 $W_n^*$ 的条件律估得很准，仍要区分以下两个增量：
$$
g_A(W_n^*)\quad\text{与}\quad g_A(Z_n+W_n^*)-g_A(Z_n).
\tag{15.3}
$$

**命题 15.2（重抽看到的是移动中心的增量）。** 对每个有界 $1$-Lipschitz 的实函数 $\phi$，令 $b_\phi(z)=\mathbb E[\phi(g_A(z+Z)-g_A(z))]$。则
$$
\mathbb E^*\phi(T_n^*)-b_\phi(Z_n)\xrightarrow{\mathbb P}0 .
\tag{15.4}
$$
当 $A$ 只有一个坐标时，$b_\phi$ 恰为常数 $\mathbb E\phi(g_A(Z))$，因此重抽相合。

**证明。** 若 $\widehat\mu_n$、$\widehat\mu_n^*$ 均在 (15.1) 的邻域，则对两者分别减去 $m(\mu)$，直接得到 $T_n^*=g_A(Z_n+W_n^*)-g_A(Z_n)$。不满足这个邻域条件的重抽概率依概率趋零：前者由样本均值一致性，后者再用 $W_n^*$ 条件紧性及缩放 $1/\sqrt n$。若 $A$ 是全部则无需这一事件。对 $w$，函数 $\phi(g_A(z+w)-g_A(z))$ 的有界性和 Lipschitz 常数一致于 $z$，故用有界 Lipschitz 距离可以将 $W_n^*$ 换成 $Z$，即得 (15.4)。单坐标时，$g_A(z+w)-g_A(z)=g_A(w)$，位置果然消去；等价地，可以直接把条件向量律投影到这一坐标。

## 15.3　一个能看见零点概率跑掉的反例

**例 15.3（两条线完全并列）。** 取 $d=2$，令每条记录的两坐标是独立公平符号。则 $\mu=(0,0)$、$\Sigma=I$，$Z=(Z_1,Z_2)$ 两分量独立标准正态，真实极限 $T=\max(Z_1,Z_2)$ 的分布函数是 $\Phi(x)^2$，所以 $\Pr(T\le0)=1/4$。记 $\Phi$ 为标准正态分布函数。固定样本位置 $z=(z_1,z_2)$，若 $z_1\ge z_2$，则
$$
g_A(z+Z)-g_A(z)\le0
\quad\Longleftrightarrow\quad
Z_1\le0,\quad Z_2\le z_1-z_2 .
$$
交换两轴处理 $z_2>z_1$，条件概率为 $\tfrac12\Phi(|z_1-z_2|)$。因此
$$
\Pr^*(T_n^*\le0)
-\tfrac12\Phi(|Z_{n,1}-Z_{n,2}|)\xrightarrow{\mathbb P}0 .
\tag{15.5}
$$
这里可以对上述矩形的两个边各加一条宽度 $\eta$ 的平滑带，把指示函数夹在 Lipschitz 函数之间。固定 $\eta$ 后可用条件向量极限，且因两个高斯边际有有界密度，替代误差至多再加常数乘 $\eta$，不随矩形阈值而变；最后让 $\eta\downarrow0$ 即得到 (15.5)。由 $Z_{n,1}-Z_{n,2}\Rightarrow N(0,2)$，这个条件概率有非退化的随机极限，不能依概率趋到 $1/4$。

因此折角造成的是“开始的位置也在同一个误差尺度上抖动”。这与[第六章](06_bootstrap_quantiles_and_endpoint_failure.md)的样本极值自助法失败不是同一个反例：此处每个坐标仍是有标准高斯极限的均值，重抽的联合向量极限并没有坏。也并非任一并列都会失败：若两个坐标的原始读数始终完全相同，变化只在对角线上，最大值在那里仍是线性的。

更一般的方向可微推断见 [Fang 与 Santos（2019）](https://academic.oup.com/restud/article/86/1/377/5094886)。[下一章](16_active_set_and_numerical_delta_bootstrap.md)将恢复 (15.3) 中前一个增量，而不再从随机折角位置做普通替换。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 设 $\mu=(2,2,1)$。求活动集和间隙，分别针对 $h=(0.1,-0.2,0.3)$ 与 $h=(0.1,-0.2,1.3)$ 计算真实最大值变化及 $g_A(h)$。后一结果为什么不反驳命题？

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 若极限 $Z\sim N(0,I_2)$，比较总体均值 $(0,-1)$ 和 $(0,0)$ 两种情况下最高均值误差的极限分布函数及其在零处的值。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 对独立标准正态 $Z_1,Z_2$，用 $\max(a,b)=(a+b+|a-b|)/2$ 求 $\mathbb E\max(Z_1,Z_2)$。给出用两坐标的线性无偏近似替代最大值时丢失的现象。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 对例 15.3 的极限重抽，给定样本位置差 $z_1-z_2=0,1,-2$，分别写出重抽增量不大于零的概率。若观察到的样本第一名领先更多，这个概率怎样变化？

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 若 $X_{i1}=X_{i2}$ 几乎必然，且单坐标方差正，说明普通重抽为何在这个并列例中相合。改变的是最大值函数，还是能实际出现的扰动方向？

</div>
