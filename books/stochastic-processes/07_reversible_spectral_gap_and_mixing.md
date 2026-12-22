# 第七章　可逆链的谱间隙与混合

两条链都可能有相同的平稳分布，向它靠近的速度却不同。第三章从转移矩阵的行重叠检查收缩；这一章把问题改写成对状态函数的作用。可逆性让转移算子在合适的内积下对称，于是可以把一份分布误差拆成几种衰减方式。还有一种误差不会减小，只是每一步换号，这正是为什么要区分两种谱间隙。

## 7.1 用平稳分布配内积

设 $S$ 是至少有两个状态的有限集，$P$ 是不可约的转移矩阵，关于处处为正的平稳分布 $\pi$ 可逆。沿用第四章命题 4.3，令
$$
Q(x,y)=\pi(x)P(x,y)=Q(y,x).
$$
对函数 $f,g:S\to\mathbb R$，记 $Pf(x)=\sum_yP(x,y)f(y)$、$\langle f,g\rangle_\pi=\sum_x\pi(x)f(x)g(x)$、$\|f\|_{2,\pi}^2=\langle f,f\rangle_\pi$。记 $\pi f=\sum_x\pi(x)f(x)$，$\operatorname{Var}_\pi(f)=\|f-\pi f\|_{2,\pi}^2$；在式中用标量 $\pi f$ 表示同值的常函数。

**命题 7.1（可逆算子的谱）。** $P$ 在上述内积下自伴且 $\|Pf\|_{2,\pi}\le\|f\|_{2,\pi}$。它的特征值可按
$$
1=\lambda_1>\lambda_2\ge\cdots\ge\lambda_{|S|}\ge-1
$$
排列，常函数对应的特征值 $1$ 为单根，并且全体中心化函数有一组由其余特征向量构成的正交归一基。

**证明。** $\langle f,Pg\rangle_\pi=\sum_{x,y}Q(x,y)f(x)g(y)$，交换 $x,y$ 并用对称性，得自伴性。由 Jensen 不等式，$(Pf(x))^2\le P(f^2)(x)$，对 $x$ 按 $\pi$ 加权并用平稳性，得 $\|Pf\|_{2,\pi}^2\le\|f\|_{2,\pi}^2$。有限维实自伴谱定理（换到一组正交归一基后是实对称矩阵的正交对角化）给出正交特征基及特征值在 $[-1,1]$ 内。

因行和为一，有 $P\mathbf1=\mathbf1$。若 $Pf=f$，在 $f$ 取得最大值的点，其转移加权平均等于最大值，故所有从该点一步可达的状态也有同一最大值。沿任意正概率路径传播，由不可约性得到 $f$ 常值。特征空间一维，而 $P$ 可对角化，故 $1$ 为单根。其他特征向量都与常函数正交，即中心化。

## 7.2 小的跨边值差意味着什么

**定义 7.2（Dirichlet 形式与谱间隙）。** 对上述转移矩阵定义
$$
\mathcal E_P(f,g)=\langle f,(I-P)g\rangle_\pi,\quad
\gamma=1-\lambda_2,\quad
\rho=\max_{2\le j\le |S|}|\lambda_j|,\quad \gamma_{\mathrm{abs}}=1-\rho .
$$
这里 $\gamma$ 是普通谱间隙，$\gamma_{\mathrm{abs}}$ 是绝对谱间隙。由命题 7.1，$\gamma>0$，但 $\gamma_{\mathrm{abs}}$ 可以为零。

**定理 7.3（Dirichlet 形式的边表示与 Poincaré 界）。** 对每个 $f,g:S\to\mathbb R$，有
$$
\mathcal E_P(f,g)=\frac12\sum_{x,y\in S}Q(x,y)(f(x)-f(y))(g(x)-g(y)).
\tag{7.1}
$$
并且
$$
\gamma=\min_{\operatorname{Var}_\pi(f)>0}\frac{\mathcal E_P(f,f)}{\operatorname{Var}_\pi(f)}.
\tag{7.2}
$$
特别地，$\operatorname{Var}_\pi(f)\le \gamma^{-1}\mathcal E_P(f,f)$，且常数 $\gamma^{-1}$ 不能减小。

**证明。** 展开式（7.1）右边。两个同点项分别按行与列求和，都给出 $\langle f,g\rangle_\pi$；两个交叉项由 $Q$ 对称都给出 $-\langle f,Pg\rangle_\pi$。取半即得边表示，包含自环也不会增加能量。

令 $h=f-\pi f$。由式（7.1），平移不改能量，且 $\operatorname{Var}_\pi(f)=\|h\|_{2,\pi}^2$。在中心化特征基中写 $h=\sum_{j\ge2}a_j v_j$，则
$$
\mathcal E_P(f,f)=\sum_{j\ge2}(1-\lambda_j)a_j^2,\qquad
\operatorname{Var}_\pi(f)=\sum_{j\ge2}a_j^2 .
$$
二者非零分母的比值是 $1-\lambda_j$ 的加权平均，最小为 $\gamma$，取 $h=v_2$ 达到。

若 $P(x,x)\ge1/2$ 对所有 $x$ 成立，称此链为懒惰链。此时 $K=2P-I$ 仍是行随机矩阵并关于 $\pi$ 自伴；同命题 7.1 中的 Jensen 估计，有 $\|Kf\|_{2,\pi}\le\|f\|_{2,\pi}$。所以 $P=(I+K)/2$ 的特征值都在 $[0,1]$，得 $\rho=\lambda_2$、$\gamma_{\mathrm{abs}}=\gamma$。不是所有可逆链都有这个性质，例如第一章的确定性交替链有 $\lambda_2=-1$，普通间隙为 $2$，绝对间隙却为零。

## 7.3 从中心化函数回到概率分布

令 $h_\mu(x)=\mu(x)/\pi(x)-1$ 表示分布 $\mu$ 相对于 $\pi$ 的中心化密度。对于 $n\ge0$，记
$$
d(n)=\max_{x\in S}\|\delta_xP^n-\pi\|_{\mathrm{TV}},\qquad
\pi_{\min}=\min_x \pi(x)>0.
$$
总变差沿用定义 3.1。任意初始分布是点质量的凸组合，由总变差的三角不等式知最坏初始差正是 $d(n)$。

**定理 7.4（绝对谱间隙控制混合）。** 对上述有限不可约可逆链，每个整数 $n\ge0$ 有
$$
\tfrac12\rho^n\le d(n)\le
\tfrac12\sqrt{\pi_{\min}^{-1}-1}\,\rho^n .
\tag{7.3}
$$
$n=0$ 时按 $\rho^0=1$，包括 $\rho=0$ 的边界情形。特别地，链向 $\pi$ 混合当且仅当 $\rho<1$；若 $\rho=0$，从第 $1$ 步起精确为平稳律。

**证明。** 由细致平衡，
$$
\frac{(\mu P)(y)}{\pi(y)}
=\sum_x\frac{\pi(x)P(x,y)}{\pi(y)}\frac{\mu(x)}{\pi(x)}
=\sum_xP(y,x)\frac{\mu(x)}{\pi(x)} .
$$
因为 $P\mathbf1=\mathbf1$，故 $h_{\mu P^n}=P^nh_\mu$。又 $\pi h_\mu=0$，由中心化特征基，$\|P^nh_\mu\|_{2,\pi}\le\rho^n\|h_\mu\|_{2,\pi}$。总变差是 $\tfrac12\sum_y\pi(y)|h_{\mu P^n}(y)|$，由 Cauchy–Schwarz 至多为相应 $L^2(\pi)$ 范数的一半。初值 $\delta_x$ 的 $\|h_{\delta_x}\|_{2,\pi}^2$ 展开即为 $\pi(x)^{-1}-1$，得上界。

为得下界，选中心化特征向量 $f$，其特征值 $\lambda$ 满足 $|\lambda|=\rho$，把 $f$ 归一为 $\max_x|f(x)|=1$，并在达到最大值绝对值的状态 $x$ 出发。因为 $\pi f=0$，
$$
|\delta_xP^n f-\pi f|=|\lambda^n f(x)|=\rho^n.
$$
同时该期望差不超过 $\sum_y|P^n(x,y)-\pi(y)|=2\|\delta_xP^n-\pi\|_{\mathrm{TV}}$，得下界。混合的充要性以及 $\rho=0$ 时的一步结论都从这两个界读出。

给定 $0<\varepsilon<1/2$，可定义 $t_{\mathrm{mix}}(\varepsilon)=\min\{n\ge0:d(n)\le\varepsilon\}$，空集时取 $+\infty$。当 $0<\rho<1$ 时，式（7.3）给出下界 $\log(1/(2\varepsilon))/(-\log\rho)$ 与上界
$$
\left\lceil\frac{\log(\sqrt{\pi_{\min}^{-1}-1}/(2\varepsilon))}{-\log\rho}\right\rceil .
$$
上界的分子为正，因为至少有两个状态，$\pi_{\min}\le1/2$。控制衰减幅度的是绝对值最大的非常数特征值，不能只盯着最大的正特征值。

**例题 7.5（等待概率不同的两站链）。** 对
$$
P=\begin{pmatrix}3/4&1/4\\ 1/8&7/8\end{pmatrix}
$$
求谱间隙、$d(n)$ 及 $t_{\mathrm{mix}}(1/16)$。

**解。** 细致平衡给出 $\pi=(1/3,2/3)$，特征值为 $1,5/8$，故普通和绝对间隙皆为 $3/8$。中心化函数空间只有一维，所以 $h_{\delta_xP^n}=(5/8)^n h_{\delta_x}$。从 $\delta_x$ 到 $\pi$ 的初始总变差为 $1-\pi(x)$，从而 $d(n)=(2/3)(5/8)^n$。代入 $n=5,6$，前者大于 $1/16$、后者小于 $1/16$，且序列递减，因此所求时间为 $6$ 步。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　设 $\pi$ 是 $S$ 上处处正的概率分布，$J$ 的每一行都是 $\pi$。令 $P=(1-a)I+aJ$，其中 $0<a\le1$。证明 $P$ 可逆，求两种谱间隙，并精确计算 $d(n)$。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　设 $P$ 可逆且不可约，状态集可分为两个非空部分 $A,B$，且每一步必从一部分跳到另一部分。证明 $\pi(A)=\pi(B)=1/2$，构造特征值 $-1$ 的特征函数，说明普通谱间隙为正仍不能混合。将 $P$ 改为 $(I+P)/2$ 后，两种间隙各为多少（用原普通间隙表示）？

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　设 $P$ 如定理 7.3，$f:S\to\mathbb R$ 满足 $\pi f=0$。证明 $(I-P)h=f$ 有唯一中心化解 $h$，并证明 $\|h\|_{2,\pi}\le\|f\|_{2,\pi}/\gamma$，且这个界的常数不能减小。指出周期性为何不妨碍这个结论。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　对三站链
$$
P=\begin{pmatrix}3/4&1/4&0\\1/4&1/2&1/4\\0&1/4&3/4\end{pmatrix},
$$
求谱和 $d(n)$，并比较从中站或端站出发到平稳律的总变差。可尝试使用向量 $(1,0,-1)$ 与 $(1,-2,1)$。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　定义 $\chi^2(\mu\mid\pi)=\sum_x(\mu(x)-\pi(x))^2/\pi(x)$。证明对每个整数 $n\ge0$，
$$
\sup_{\mu\ne\pi}\frac{\chi^2(\mu P^n\mid\pi)}{\chi^2(\mu\mid\pi)}=\rho^{2n},
$$
这里上确界取遍概率分布。提示：检查一个中心化特征函数乘上足够小的实数后，如何变成某个概率分布的中心化密度。

</div>
