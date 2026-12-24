# 第二十二章　沿着质量实际移动，熵为什么是一条凸曲线

把两个概率密度逐点混合是一种插值，把第一份质量按最优对应关系逐颗搬到第二份则是另一种。第二种插值中密度变化不只取决于质量走了多远，也取决于附近粒子相互拉开或压缩多少；这一信息被输运映射导数的行列式记录。沿最优位移插值，行列式各伸缩方向恰能线性混合，因而熵的二阶变化可以逐项算成非负平方。

## 22.1 先固定可逐点换元的正则类

在 $\mathbb R^d$ 上取严格正且 $C^1$ 的概率密度 $\rho_0$，假定它有有限二阶矩，且 $\int\rho_0|\log\rho_0|<\infty$。给定 $C^2$ 凸函数 $\phi$，要求存在常数 $0<c\le C<\infty$ 使
$$
 cI\le D^2\phi(x)\le CI\qquad(x\in\mathbb R^d).
 \tag{22.1}
$$
令 $T=\nabla\phi$，$\mu_0=\rho_0\,dx$、$\mu_1=T_\#\mu_0$。在这套条件下，下面计算都能逐点或在积分中验证，不先假定对任意非光滑最优映射成立。

**引理 22.1（正则的位移测地线）。** 对 $0\le t\le1$，令
$$
 T_t(x)=(1-t)x+tT(x),\qquad \mu_t=(T_t)_\#\mu_0 .
$$
则每个 $T_t$ 都是可逆的 $C^1$ 映射，有 $C^1$ 逆；且 $\mu_t$ 是常速 $W_2$ 测地线：
$$
 W_2(\mu_s,\mu_t)=|t-s|\,W_2(\mu_0,\mu_1),\qquad
 W_2(\mu_0,\mu_1)^2=\int\|T(x)-x\|^2\rho_0(x)\,dx .
 \tag{22.2}
$$

**证明。** $T_t$ 是 $\phi_t(x)=(1-t)\|x\|^2/2+t\phi(x)$ 的梯度，Hessian 下界为 $\min(1,c)I$，因此严格单调且局部可逆。对任一 $y$，函数 $\phi_t(x)-y\cdot x$ 有正二次下界，故趋于无穷，取得唯一极小值；在极小值处梯度为 $y$。这证明全局双射与全局 $C^1$ 逆。

第二式的最优性可用第十六章的凸梯度输运原理：Fenchel 不等式 $\phi(x)+\phi^*(y)\ge x\cdot y$ 在 $y=T(x)$ 时取等，所以此配对在固定两边边缘分布的所有耦合中最大化 $\int x\cdot y$，亦即最小化平方距离。由 (22.1) 两个凸共轭函数有至多二次增长，其积分有限。对中间两时刻，配对 $(T_s(x),T_t(x))$ 给 $W_2(\mu_s,\mu_t)$ 的上界 $|t-s|W_2(\mu_0,\mu_1)$。在 $0\le s\le t\le1$ 时沿 $0,s,t,1$ 用三角不等式，三个上界的和正好等于端点距离，故每个都必须取等。

## 22.2 熵的曲率来自行列式的对数

定义密度的熵泛函
$$
 \mathcal H(\rho)=\int_{\mathbb R^d}\rho\log\rho\,dx .
$$
注意这里采用的是 $\rho\log\rho$，与有些物理记号中的熵相差负号。设 $\mu_t=\rho_tdx$。

**定理 22.2（熵的位移凸性）。** 在上述正则类中，若 $\lambda_j(x)>0$ 是 $DT(x)$ 的特征值，则
$$
 \mathcal H(\rho_t)=\mathcal H(\rho_0)
       -\int \rho_0(x)\log\det((1-t)I+tDT(x))\,dx,
 \tag{22.3}
$$
且
$$
 \frac{d^2}{dt^2}\mathcal H(\rho_t)
   =\int\rho_0(x)\sum_{j=1}^d
      \frac{(\lambda_j(x)-1)^2}{(1-t+t\lambda_j(x))^2}\,dx\ge0 .
 \tag{22.4}
$$
因而 $\mathcal H(\rho_t)\le(1-t)\mathcal H(\rho_0)+t\mathcal H(\rho_1)$。若某个内点取得该弦线等号，则 $T$ 必是平移。位移凸性的一般思想见 McCann 的 [A Convexity Principle for Interacting Gases](https://www.sciencedirect.com/science/article/pii/S0001870897916340)。

**证明。** 从换元公式，
$$
 \rho_t(T_t(x))\det DT_t(x)=\rho_0(x).
$$
对两边取对数，再将 $\int\rho_t\log\rho_t$ 换回 $x$ 积分，得到 (22.3)。矩阵 $DT$ 对称正定，故 $\det DT_t=\prod_j(1-t+t\lambda_j)$。将对数展开成和，逐项求两次导数给 (22.4)；(22.1) 保证各分母统一远离零、分子有界，所以可以在积分号下求导。结论随非负二阶导数而来。若某一内点达弦线等号，凸函数必须在整段为仿射，因此二阶导数处处为零。正密度、各项非负和 $DT$ 的连续性迫使所有 $\lambda_j(x)=1$，即 $DT(x)=I$；在连通的 $\mathbb R^d$ 上，$T(x)-x$ 因此为常向量。反之平移让行列式恒为一，熵保持不变。

## 22.3 势能的 Hessian 给自由能再加一层曲率

设 $V$ 为 $C^2$ 函数，满足 $D^2V\ge\kappa I$ 且 Hessian 范数有全局上界。它的增长至多二次，所以对这类密度，定义
$$
 \mathcal F(\rho)=\mathcal H(\rho)+\int V(x)\rho(x)\,dx
$$
的各项有限。

**推论 22.3（自由能的位移强凸性）。** 有
$$
 \mathcal F(\rho_t)\le(1-t)\mathcal F(\rho_0)+t\mathcal F(\rho_1)
       -\frac{\kappa}{2}\,t(1-t)W_2(\mu_0,\mu_1)^2.
 \tag{22.5}
$$

**证明。** 令 $D(x)=T(x)-x$，势能沿测地线等于 $\int V(x+tD(x))\rho_0(x)\,dx$。对每个 $x$，其二阶导数为 $D(x)^{\mathsf T}D^2V(x+tD(x))D(x)\ge\kappa\|D(x)\|^2$。Hessian 上界及 $D$ 的至多线性增长允许对积分求导。再加 (22.4)，自由能的二阶导数至少是常数 $\kappa W_2^2$，减去 $(\kappa W_2^2/2)t^2$ 后的函数为凸，从弦线界整理即得 (22.5)。当 $\kappa>0$ 且两端分布不同，这比普通的凸性多出严格的中点下降量。

## 22.4 习题

<div data-mb-exercise="ch22-ex01">

**22.1** 取 $T(x)=a x$，$a>0$。直接计算 $\mathcal H(\rho_t)-\mathcal H(\rho_0)$、其二阶导数及 $W_2^2$。写明何时二阶导数为零。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2** 取 $T(x)=x+b$ 且 $V(x)=\kappa\|x\|^2/2$。证明 (22.5) 在整条测地线上恰取等号。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3** 在 $\mathbb R^2$ 中取 $T(x_1,x_2)=(2x_1,x_2/2)$。比较初末熵，在 $t=1/2$ 处计算熵的变化，并解释为何相同的初末熵不意味着中间曲线恒定。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4** 对满足 (22.1) 的 $T$，证明其插值 $T_t$ 的逆 Lipschitz 常数至多为 $[(1-t)+tc]^{-1}$。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5** 若两份不同的密度都是同一个自由能在某个集合中的最小化者，而该集合含二者之间上述正则位移测地线，证明在 $\kappa>0$ 时产生矛盾。为什么仅有线性混合的封闭性还不够使用这个证明？

</div>

[查看习题解答](SOLUTIONS.md#第二十二章)
