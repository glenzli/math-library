# 第七章　Riesz 能量与平面上的典型投影

把平面上一张点图投到一条直线上。某些方向会把原来隔得很远的点压在一起，所以仅靠覆盖定义，只能说明投影后维数不会增加。要证明一般方向下也没有不必要的损失，可以把问题改成两点之间的作用力：一对点投得越近，给出的数越大。若这个数对所有方向和所有点对的平均仍然有限，就能控制几乎每个方向的近距离堆积。

## 7.1 用点对的距离衡量集中

以下 $d\ge1$、$t>0$，测度都指 $\mathbb R^d$ 上有限非负的 Borel 测度。

**定义 7.1（Riesz 能量）。** 对测度 $\mu$，定义
$$
I_t(\mu)=\int_{\mathbb R^d}\int_{\mathbb R^d}|x-y|^{-t}\,d\mu(y)\,d\mu(x).
\tag{7.1}
$$
当 $x=y$ 时，核取 $+\infty$。非负性使二重积分允许取无穷，没有条件收敛或积分次序的问题。还记
$$
U_t^\mu(x)=\int_{\mathbb R^d}|x-y|^{-t}\,d\mu(y),
$$
它是由非负可测核积分所得的 Borel 函数。若 $\mu$ 有正质量的原子，则该原子与自身的点对已使能量为无穷；没有原子只排除了这种单独的障碍，并不自动保证能量有限。

**引理 7.2（球计数公式）。** 设 $\mu$ 如上，则
$$
I_t(\mu)=t\int_0^\infty r^{-t-1}\left[\int_{\mathbb R^d}
\mu(\overline B(x,r))\,d\mu(x)\right]\,dr .
\tag{7.2}
$$
若 $\mu$ 的总质量为 $M$，且满足 $\mu(\overline B(x,r))\le Ar^s$ 对所有 $x$ 与 $0<r\le1$ 成立，其中 $s>t$，则 $I_t(\mu)\le tAM/(s-t)+M^2$。

**证明。** 对距离 $a\ge0$，有 $a^{-t}=t\int_0^\infty r^{-t-1}\mathbf1_{\{a\le r\}}\,dr$，$a=0$ 时两边都无限。代入式（7.1）并用 Tonelli 定理，得到式（7.2）。在 $r\le1$ 时括号内不超过 $AMr^s$，积分上界为 $tAM/(s-t)$；在 $r>1$ 时括号内不超过 $M^2$，剩余积分不超过 $M^2$。

**命题 7.3（有限能量给出维数下界）。** 设 $E\subseteq\mathbb R^d$ 为 Borel 集，$\mu$ 为集中在 $E$ 上的有限非零测度。若 $I_t(\mu)<\infty$，则 $\mathcal H^t(E)>0$，因而 $\dim_H E\ge t$。

**证明。** $\int U_t^\mu\,d\mu=I_t(\mu)<\infty$，故 $U_t^\mu$ 在 $\mu$ 几乎处处有限。存在有限常数 $L>0$，使 $A=\{x\in E:U_t^\mu(x)\le L\}$ 具有正质量。对每个 $z\in A$ 和 $r>0$，因为核在闭球 $\overline B(z,r)$ 内至少为 $r^{-t}$，有 $\mu(\overline B(z,r))\le Lr^t$。

令 $\nu$ 为 $\mu$ 在 $A$ 上的限制。对任意球 $\overline B(x,r)$，若它与 $A$ 不交，则其 $\nu$ 质量为零；否则从交中取 $z$，由三角不等式 $\overline B(x,r)\subseteq\overline B(z,2r)$。于是 $\nu(\overline B(x,r))\le L(2r)^t$，可用命题 6.2 得到 $\mathcal H^t(E)>0$。取子集这一步是必要的：能量的积分有限，首先只控制了绝大多数点的势，而不是给出每个球心统一的势上界。

**推论 7.4（紧集的能量刻画）。** 对非空紧集 $E\subseteq\mathbb R^d$，
$$
\dim_HE=\sup\{t>0:\text{存在集中于 }E\text{ 的 Borel 概率测度 }\mu
 \text{ 使 } I_t(\mu)<\infty\},
\tag{7.3}
$$
若右边的指数集合为空，上确界约定为 $0$。

**证明。** 命题 7.3 直接给出右侧不超过维数。若 $0<t<\dim_HE$，取 $t<s<\dim_HE$。由定理 6.5，可在 $E$ 上放一份概率测度，满足 $s$ 次方球增长界。引理 7.2 给出它的 $t$-能量有限。令 $t$ 从下方逼近维数即可。这个论证不保证临界指数 $t=\dim_HE$ 也具有有限能量。

## 7.2 把点对朝不同角度投下去

对 $0\le\theta<\pi$，记 $e_\theta=(\cos\theta,\sin\theta)$，$P_\theta:\mathbb R^2\to\mathbb R$ 定义为 $P_\theta x=\langle x,e_\theta\rangle$。这是把正交投影到该方向直线后，用单位向量表示为一个标量。对于平面测度 $\mu$，写 $\mu_\theta=(P_\theta)_*\mu$。

**引理 7.5（投影能量的方向平均）。** 对 $0<t<1$，令
$$
c_t=\frac1\pi\int_0^\pi|\cos\theta|^{-t}\,d\theta.
$$
则 $0<c_t<\infty$，而对平面有限非负 Borel 测度 $\mu$，
$$
\frac1\pi\int_0^\pi I_t(\mu_\theta)\,d\theta=c_t I_t(\mu)
\tag{7.4}
$$
两端可取无穷。

**证明。** 对非零 $w\in\mathbb R^2$，选一个方向角 $\varphi$ 使 $w=|w|e_\varphi$，则 $|P_\theta w|^{-t}=|w|^{-t}|\cos(\theta-\varphi)|^{-t}$。后一个角度因子以 $\pi$ 为周期，所以它在任一长度为 $\pi$ 的区间的积分相同。在 $\pi/2$ 附近，令 $u=|\theta-\pi/2|$，有 $|\cos\theta|=\sin u\ge2u/\pi$ 对 $0\le u\le\pi/2$ 成立（正弦曲线在该区间位于端点弦线上方）。因此 $|\cos\theta|^{-t}\le(\pi/2)^t u^{-t}$，$t<1$ 时在零附近可积，且 $c_t$ 有限为正。若 $w=0$，角平均和 $c_t|w|^{-t}$ 都按无穷解释。

按照推前测度的积分公式，对每个 $\theta$，
$$
I_t(\mu_\theta)=\int\int |P_\theta(x-y)|^{-t}\,d\mu(x)\,d\mu(y).
$$
联合核非负 Borel 可测，包括零投影处的无穷值。因此可用 Tonelli 先算关于 $\theta$ 的平均，再积分于各点对，所得就是式（7.4）。

这个计算允许极少数方向把许多点压在一起。它控制的是对角度的积分，无法单凭这一步估计每一个方向。

## 7.3 平面投影的典型维数

**定理 7.6（平面正交投影，紧集的维数情形）。** 对任意非空紧集 $E\subseteq\mathbb R^2$，对 Lebesgue 几乎每个 $\theta\in[0,\pi)$，
$$
\dim_H P_\theta(E)=\min(1,\dim_H E).
\tag{7.5}
$$

**证明。** 投影不扩大距离。对 $E$ 的任意小尺度覆盖取像，得到对 $P_\theta(E)$ 的同尺度覆盖，直径幂费用不增，因此 $\dim_H P_\theta(E)\le\dim_HE$。另外 $P_\theta(E)$ 是实轴上的有界集，用边长 $\delta$ 的区间可由不超过常数乘 $\delta^{-1}$ 个区间覆盖；每个指数大于 $1$ 的费用都能趋零。所以 $\dim_H P_\theta(E)\le1$。若 $\dim_HE=0$，上界已经给出对全部方向的等式。

现在令 $D=\min(1,\dim_HE)>0$。对每个有理数 $t$ 满足 $0<t<D$，由推论 7.4，存在集中于 $E$ 的概率测度 $\mu$ 使 $I_t(\mu)<\infty$，这里的 $\mu$ 可以随 $t$ 变。由引理 7.5，$\theta\mapsto I_t(\mu_\theta)$ 的积分有限，所以对几乎每个 $\theta$，推前测度 $\mu_\theta$ 的 $t$-能量有限。它集中在紧集 $P_\theta(E)$ 上，由命题 7.3 得 $\dim_H P_\theta(E)\ge t$。取所有这些有理数的全测度方向集的可数交，再令 $t$ 从下方逼近 $D$，即得式（7.5）。

当 $\dim_HE\ge1$ 时，这里得到的是几乎每个投影的维数为 $1$，不是投影的长度为正；两者不同。证明中的有限角度积分只用了 $t<1$，不能在最后一步把 $t$ 改成 $1$ 再使用同一积分。

**例题 7.7（坐标方向可以是例外）。** 设 $C$ 是第二章的三分 Cantor 集，$E=C\times C$。求 $E$ 的 Hausdorff 维数，并比较两个坐标轴方向与几乎所有方向的投影维数。

**解。** 记 $s=\log2/\log3$。第 $n$ 层有 $4^n$ 个柱区间的乘积覆盖 $E$，每个乘积的直径是 $\sqrt2\,3^{-n}$，所以对 $t>2s$，覆盖在 $t$ 次的费用 $(\sqrt2)^t(4\cdot3^{-t})^n\to0$。故 $\dim_HE\le2s$。另一方面，命题 2.4 的自然概率测度在任意长度至多 $1$ 的闭区间上满足命题 2.6 的 $s$ 次界。平面半径 $r\le1/2$ 的球包含在两个长度 $2r$ 的闭区间之积中，故产品概率 $\mu\otimes\mu$ 对它的质量至多 $4(2r)^{2s}$。对 $r>1/2$ 可用总质量 $1$ 并放大常数。命题 6.2 因而给出 $\dim_HE\ge2s$。

于是 $\dim_HE=2\log2/\log3>1$。投到任一坐标轴都只得到 $C$，维数是 $s<1$；定理 7.6 却表明几乎所有方向都得到维数 $1$。这里例外方向的损失可以直接用两个坐标的重复结构解释。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　设 $\mu$ 是 $[0,1]$ 上的 Lebesgue 长度测度。求 $I_t(\mu)$ 对所有 $t>0$ 的值（允许为无穷）。说明为何对角线本身没有质量，仍可能有无穷能量。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　设 $E$ 是 Borel 集，$\mu$ 集中在 $E$ 上，总质量 $M>0$，且 $I_t(\mu)=I<\infty$。用命题 7.3 的证明得到定量界 $\mathcal H_\infty^t(E)\ge M^2/(2^{t+2}I)$。提示：取势不超过 $2I/M$ 的部分。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　设 $\mu$ 为三分 Cantor 集的自然测度，$s=\log2/\log3$。验证 $I_t(\mu)<\infty$ 当且仅当 $0<t<s$。提示：两次独立抽样得到同一第 $n$ 层柱集的概率为 $2^{-n}$，将这一信息用在式（7.2）的各个三进尺度区间。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　设 $\mu$ 是平面上有限非零无原子 Borel 测度。证明若 $t\ge1$，则 $\int_0^\pi I_t(\mu_\theta)\,d\theta=+\infty$。再以单位圆盘上的归一化面积测度为例，核对 $I_1(\mu)$ 可以有限，而投影的一次能量方向平均仍然无限。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　设 $C$ 为三分 Cantor 集，证明和集 $C+C=\{x+y:x,y\in C\}$ 等于 $[0,2]$，从而 $(C\times C)$ 在 $\theta=\pi/4$ 的投影是一整段。提示：用首位数字 $0,2,4$ 把任意 $z\in[0,2]$ 化为同一区间中的下一步问题。

</div>
