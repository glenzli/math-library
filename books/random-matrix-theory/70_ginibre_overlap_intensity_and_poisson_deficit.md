# 第七十章　在圆盘的任意位置观测重叠：行列式与 Poisson 缺口

第六十九章在圆心处得到了完整的重叠分布。离开圆心时，剩余谱点相对于被观测点的距离不再有简单的独立径向表示；不过重叠的一阶条件矩有另一种精确算法。把它乘进谱联合密度后，原来的两点间距平方因子恰好各被加上一。这将期望问题化成一个三对角矩行列式，最终可由 Poisson 分布离固定门槛还有多远来表达。

## 70.1　带重叠权重的一点强度

使用未缩放复 Ginibre 矩阵 $G$ 的带标签简单谱。记其联合密度为 $p_n$，第二十章的一点强度为
$$
\rho_n(z)=\frac{e^{-|z|^2}}{\pi}\sum_{k=0}^{n-1}\frac{|z|^{2k}}{k!},
\qquad \int_{\mathbb C}\rho_n(z)\,d^2z=n.
$$
因此 $\rho_n/n$ 才是均匀随机标签的概率密度。记每个谱点的重叠为 $O_i$，定义加权强度 $\mathcal O_n$ 满足
$$
\mathbb E\sum_{i=1}^n O_i h(z_i)
=\int_{\mathbb C}h(z)\mathcal O_n(z)\,d^2z
\quad(h\ge0\text{ 可测}).
\tag{70.1}
$$
由标签对称性和第六十八章的条件均值，Tonelli 定理给出
$$
\mathcal O_n(z)=\frac{ne^{-|z|^2}}{n!\prod_{k=0}^{n-1}(\pi k!)}
\int_{\mathbb C^{n-1}}
|\Delta(\zeta)|^2
\prod_{i=1}^{n-1}\bigl(|z-\zeta_i|^2+1\bigr)e^{-|\zeta_i|^2}\,d^2\zeta_i.
\tag{70.2}
$$
这是因为联合密度中的 $|z-\zeta_i|^2$ 与重叠期望中的 $1+|z-\zeta_i|^{-2}$ 相乘；相等谱点为零面积的集合，可直接使用左端的连续多项式表达。固定 $z$ 时积分有限（多项式乘高斯）。进一步，
$$
\mathbb E[O_1\mid z_1=z]=\mathcal O_n(z)/\rho_n(z)
\tag{70.3}
$$
给出对带标签谱点位置取条件的连续版本，分母处处正。这里没有把不同谱点的重叠假定独立。

## 70.2　高斯正交多项式化为三对角行列式

令 $m=n-1$，$s=|z|^2$。将 Vandermonde 的单项式列转为标准高斯面积下的正交基 $\psi_k(u)=u^k/\sqrt{\pi k!}$，$0\le k<m$；内积的权重为 $e^{-|u|^2}d^2u$。定义矩阵
$$
M_m(z)_{jk}=\int_{\mathbb C}\overline{\psi_j(u)}\psi_k(u)
 \bigl(|z-u|^2+1\bigr)e^{-|u|^2}\,d^2u,\quad 0\le j,k<m.
$$

**引理 70.1（带二次权的矩）。** $M_m(z)$ 是 Hermitian 三对角矩阵，其对角元为 $s+k+2$，在 $j=k+1$ 处为 $-\bar z\sqrt{k+1}$，转置位置取共轭。令 $D_m(s)=\det M_m(z)$、$D_0=1$，则
$$
D_1=s+2,\quad
D_m=(s+m+1)D_{m-1}-s(m-1)D_{m-2}\quad(m\ge2).
\tag{70.4}
$$

**证明。** 角度积分给 $\int\bar\psi_j\psi_k e^{-|u|^2}d^2u=\delta_{jk}$；带 $|u|^2$ 时仅对角非零，其值为 $k+1$。乘 $u$ 将 $\psi_k$ 变成 $\sqrt{k+1}\psi_{k+1}$，乘 $\bar u$ 则得到共轭转置的矩。展开 $|z-u|^2+1=s+|u|^2+1-\bar z u-z\bar u$，得到所述三对角结构。对行列式沿最后一行展开，唯一非对角项配成两个相邻元素的乘积 $s(m-1)$，得到 (70.4)。证毕。

**引理 70.2（显式行列式）。** 对整数 $m\ge0$，
$$
D_m(s)=m!\sum_{k=0}^m(m+1-k)\frac{s^k}{k!}.
\tag{70.5}
$$

**证明。** 先令 $F_m=D_m-mD_{m-1}$（$m\ge1$）。从 (70.4) 得 $F_m=D_{m-1}+sF_{m-1}$（$m\ge2$），且 $F_1=1+s$。同时归纳 (70.5) 与
$$
F_m=m!\sum_{k=0}^m s^k/k!.
$$
二式在 $m=1$ 及所需的 $D_0$ 成立。假定前一步成立，将它们代入 $F_m=D_{m-1}+sF_{m-1}$，其中 $s^k/k!$ 的两部分系数分别为 $(m-1)!(m-k)$（若 $k<m$）和 $(m-1)!k$（若 $k\ge1$）；加和为 $m!$，含两端点。随后 $D_m=mD_{m-1}+F_m$ 给出 (70.5)。证毕。

## 70.3　点强度公式和均匀标签的总体均值

**定理 70.3（重叠强度与 Poisson 缺口）。** 对 $n\ge1$，有
$$
\mathcal O_n(z)=\frac{e^{-s}}{\pi}
  \sum_{k=0}^{n-1}(n-k)\frac{s^k}{k!},
\qquad
\mathbb E[O_1\mid z_1=z]=
\frac{\sum_{k=0}^{n-1}(n-k)s^k/k!}{\sum_{k=0}^{n-1}s^k/k!}.
\tag{70.6}
$$
若 $P\sim\operatorname{Pois}(s)$，则条件均值还等于 $\mathbb E[n-P\mid P\le n-1]$。

**证明。** 把 (70.2) 中的 Vandermonde 改为 $\det[\psi_{j-1}(\zeta_i)]$，会提出常数 $\prod_{k=0}^{m-1}\pi k!$（对绝对平方）。再将两个行列式展开为排列和，对各 $\zeta_i$ 分别积分，按相对排列组合，可得
$$
\int_{\mathbb C^m}|\Delta(\zeta)|^2\prod_i(|z-\zeta_i|^2+1)e^{-|\zeta_i|^2}\,d^2\zeta_i
=m!\left(\prod_{k=0}^{m-1}\pi k!\right)D_m(s).
$$
有限项均绝对可积，故展开合法。代回 (70.2)，因 $nm!/n!=1$，得到 $e^{-s}D_{n-1}(s)/[\pi(n-1)!]$。应用引理 70.2，即得第一式；除以 $\rho_n(z)$ 得第二式。将分子分母同乘 $e^{-s}$ 即为相应 Poisson 条件期望。当 $n=1$ 时全程采用空行列式，第二式为一。证毕。

这个缺口不是谱点计数的真实随机变量，而是用于计算条件重叠**均值**的辅助 Poisson 随机变量。实际重叠的条件分布一般并非 Poisson 变换；圆心的反例甚至有无穷二阶矩。

**推论 70.4（均匀标签重叠的无条件一阶矩）。** $\mathbb E O_1=(n+1)/2$。

**证明。** 用 (70.1) 取 $h=1$，标签对称性给 $n\mathbb E O_1=\int\mathcal O_n(z)\,d^2z$。极坐标对任意非负整数 $k$ 有 $\int_{\mathbb C}e^{-|z|^2}|z|^{2k}d^2z/\pi=k!$，所以右端为 $\sum_{k=0}^{n-1}(n-k)=n(n+1)/2$。证毕。

## 习题

[查看本章题解](SOLUTIONS.md#第七十章)

<div data-mb-exercise="ch70-ex01">

**习题 70.1。** 直接写出 $m=2$ 的矩阵 $M_2(z)$，计算它的行列式，再与 (70.5) 比较；注意两个非对角元的共轭关系。

</div>

<div data-mb-exercise="ch70-ex02">

**习题 70.2。** 用 (70.4) 或 (70.5) 计算 $D_3(s)$，并求 $n=4$、$s=1$ 时带标签点的条件重叠均值，给出确切分数。

</div>

<div data-mb-exercise="ch70-ex03">

**习题 70.3。** 对 $n=2$ 给出随 $s$ 变化的条件均值，在 $s=0$、$s\to\infty$ 时分别计算极限，并解释这两个值与重叠下界的关系。

</div>

<div data-mb-exercise="ch70-ex04">

**习题 70.4。** 设 $h(z)=|z|^2$，通过 (70.6) 计算 $\mathbb E[O_1|z_1|^2]$，最后将有限求和化为显式关于 $n$ 的多项式。

</div>

<div data-mb-exercise="ch70-ex05">

**习题 70.5。** 定义 $Q_s$ 为 $\operatorname{Pois}(s)$ 条件于 $Q_s\le n-1$ 的随机变量（这里用该符号直接表示截断分布）。对 $s>0$ 证明 $d\mathbb E Q_s/ds=\operatorname{Var}(Q_s)/s$。据此证明 $n>1$ 时条件重叠均值为 $s$ 的严格递减函数。

</div>
