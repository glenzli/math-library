# 第二十二章　带三次正则的 Newton 步，怎样同时检查梯度和负曲率

把一次三次模型真的用在原问题上，重要的不只是「这一步算出来了」，还要知道它换来了什么。如果只看新点的梯度，可能停在一个明明有下降方向的鞍点。如果只看曲率，也可能离驻点很远。本章用同一个步长同时控制这两项，并解释为什么子问题不一定每次都解到机器精度，关键是残差不能比这一步原本提供的下降还贵。

## 22.1 什么时候三次模型确实盖住目标函数

设 $f:\mathbb R^n\to\mathbb R$ 为二次连续可微函数，有有限下界 $f_{\inf}$，且 Hessian 关于算子范数全局 $L$-Lipschitz。固定 $\sigma>0$ 且 $\sigma\ge L/2$。在点 $x$ 处记 $g=\nabla f(x)$、$H=\nabla^2 f(x)$，用[上一章](21_cubic_regularization_global_certificate_and_hard_case.md)的 $m_\sigma$ 选择步 $p$。

令 $r=\|p\|$。沿线段积分两次，可以把 Taylor 二次余项写成
$$
 f(x+p)-f(x)-g^{\mathsf T}p-\tfrac12p^{\mathsf T}Hp
  =\int_0^1(1-t)\,p^{\mathsf T}[\nabla^2 f(x+tp)-H]p\,dt.
$$
其绝对值不超过 $Lr^3\int_0^1(1-t)t\,dt=Lr^3/6$。同样，梯度只需积分一次，得到
$$
 \|\nabla f(x+p)-g-Hp\|\le\tfrac L2 r^2,\qquad
 \|\nabla^2 f(x+p)-H\|\le Lr.
 \tag{22.1}
$$
由 $\sigma\ge L/2$ 可知 $f(x+p)-f(x)\le m_\sigma(p)$。这条上界比较的是实际目标值与模型值，不是把两者认作相等。

## 22.2 一个步长，三笔账

**定理 22.1（精确步的下降及二阶检验）。** 若 $p$ 是三次模型的全局极小点，$x_+=x+p$，则
$$
 \begin{aligned}
 f(x)-f(x_+) &\ge \tfrac{\sigma}{6}r^3,\\
 \|\nabla f(x_+)\| &\le (\sigma+L/2)r^2,\\
 \lambda_{\min}(\nabla^2 f(x_+))&\ge-(\sigma+L)r.
 \end{aligned}
 \tag{22.2}
$$

**证明。** 上一章的证书给出 $g+Hp=-\sigma r p$、$p^{\mathsf T}Hp\ge-\sigma r^3$。把第一式与 $p$ 作内积，可将模型值写成
$$
 m_\sigma(p)=-\tfrac12p^{\mathsf T}Hp-\tfrac{2\sigma}{3}r^3
             \le-\tfrac{\sigma}{6}r^3 .
$$
结合上节的上界得下降式。梯度项由 (22.1) 与 $\|g+Hp\|=\sigma r^2$ 给出。最后，对单位向量 $u$，证书给出 $u^{\mathsf T}Hu\ge-\sigma r$，由 Hessian 变化界再减去至多 $Lr$，得最小特征值的下界。$\square$

特别地，若 $r=0$，则 $x_+=x$ 已满足梯度为零、Hessian 半正定；光看零梯度却不能得出同一结论。在 $\nabla f(x)=0$ 而 $\lambda_{\min}(H)<0$ 时，三次模型会在最低特征空间走一个非零步，见习题 22.3。

## 22.3 多少步够获得一个二阶近似驻点

按 $x_{k+1}=x_k+p_k$ 更新，写 $r_k=\|p_k\|$。若共走了 $N\ge1$ 步，下降式求和给
$$
 \sum_{k=0}^{N-1}r_k^3\le\frac{6(f(x_0)-f_{\inf})}{\sigma}.
 \tag{22.3}
$$
所以必有一个**同一编号**的 $k$ 满足 $r_k\le[6(f(x_0)-f_{\inf})/(\sigma N)]^{1/3}$。给定 $\varepsilon_g,\varepsilon_H>0$，取
$$
 \rho=\min\left\{\sqrt{\frac{\varepsilon_g}{\sigma+L/2}},
                    \frac{\varepsilon_H}{\sigma+L}\right\}.
$$
只要 $N\ge1$ 且
$$
 N\ge\frac{6(f(x_0)-f_{\inf})}{\sigma\rho^3},
 \tag{22.4}
$$
就能在前 $N$ 个新点里同时找到 $\|\nabla f\|\le\varepsilon_g$、$\lambda_{\min}(\nabla^2 f)\ge-\varepsilon_H$ 的一点。若 $\varepsilon_g=\varepsilon$、$\varepsilon_H=\sqrt\varepsilon$，则 $\rho$ 正比于 $\sqrt\varepsilon$，上界为 $O(\varepsilon^{-3/2})$。原始方法可参阅 [Nesterov 与 Polyak（2006）](https://doi.org/10.1007/s10107-006-0706-8)，这里的系数与本书将正则项写作 $\sigma\|p\|^3/3$ 的约定相配。

这条界数的是外层步，而不是每步里求特征值和解线性方程的总工作量。它保证找到二阶近似驻点，不保证找到全局最优点。继续迭代时，(22.3) 还给出 $r_k\to0$，所以若迭代有收敛子列，其极限满足二阶驻点条件；但有界性和整个序列的收敛都不能从这条求和式直接读出。

## 22.4 只做近似子问题，保留哪些证书

**命题 22.2（与步长配套的残差）。** 设 $\eta,\theta\ge0$ 且 $c=\sigma/6-\eta-\theta/2>0$。若某个试探步满足
$$
 \|g+(H+\sigma r I)p\|\le\eta r^2,\qquad
 H+\sigma r I\succeq-\theta r I,\qquad r=\|p\|,
 \tag{22.5}
$$
则
$$
 \begin{aligned}
 f(x)-f(x+p)&\ge c r^3,\\
 \|\nabla f(x+p)\|&\le(\sigma+L/2+\eta)r^2,\\
 \lambda_{\min}(\nabla^2 f(x+p))&\ge-(\sigma+L+\theta)r.
 \end{aligned}
 \tag{22.6}
$$
因此若每步都核对 (22.5)，仍有相同的复杂度阶：把 (22.3) 右端换成 $(f(x_0)-f_{\inf})/c$，阈值 $\rho$ 用 (22.6) 的常数重算。

**证明。** 设 $e=g+(H+\sigma r I)p$。将 $g=e-Hp-\sigma r p$ 代入 (21.1)，得到 $m_\sigma(p)=e^{\mathsf T}p-\tfrac12p^{\mathsf T}Hp-\tfrac{2\sigma}{3}r^3$。第一条残差使 $e^{\mathsf T}p\le\eta r^3$；第二条给 $p^{\mathsf T}Hp\ge-(\sigma+\theta)r^3$。代入便得 $m_\sigma(p)\le-c r^3$，再用 Taylor 上界。另两式分别在梯度中多计 $\|e\|$，在曲率中多减 $\theta r$。当 $r=0$，(22.5) 明确要求 $g=0$ 与 $H\succeq0$，不会把任意零步误判为收敛。$\square$

一个绝对固定的梯度残差阈值，在步长小到一定程度时会压过 $r^2$ 这一尺度。若只把子问题当作「找到一个梯度很小的步」，也可能漏掉负曲率；只有把下降、残差和曲率放在同一个尺度上，小步的意义才完整。

## 习题

<div data-mb-exercise="ch22-ex01">

**22.1　三次余项的常数。** 对 $L>0$ 取 $f(t)=L|t|^3/6$。检查它的 Hessian 的 Lipschitz 常数，说明在零点处二阶模型加 $\sigma|p|^3/3$ 为何恰在 $\sigma\ge L/2$ 时盖住真实增量。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2　一个可解的局部速度。** 取 $f(x)=\mu x^2/2$，其中 $\mu>0$。设 $x>0$，证明精确步 $p=-r$ 且 $r$ 满足 $\mu r+\sigma r^2=\mu x$。由此给出新点 $x_+$ 关于 $x$ 的二次上界，判断接近零时是否为二次收敛。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3　零梯度的起点仍该走。** 取 $f(x)=(x^2-1)^2/4$，从 $x=0$ 出发，选 $\sigma\ge3$。求三次模型的两个最优步，核对在相关线段上可以用 $L=6$，再直接计算真实目标下降，验证它满足 (22.2)。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4　不要给两种驻点条件分别挑点。** 设 $L=2,\ \sigma=1$，$f(x_0)-f_{\inf}=1/6$。目标为 $\|\nabla f\|\le1/4$ 与 $\lambda_{\min}(\nabla^2f)\ge-1/2$。由 (22.2) 求可行步长阈值，并给出 (22.4) 可保证的整数步数。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5　近似求解的容错预算。** 在 (22.5) 取 $\eta=\sigma/24$、$\theta=\sigma/12$，算出可保证的下降系数 $c$。再造一个在 $p=0$ 时梯度残差已为零，却绝不能通过 (22.5) 的模型，并说明这是什么错误停止。

</div>
