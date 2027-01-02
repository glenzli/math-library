# 第一百一十五章　平方运输熵不等式的线性化与 Poincaré 不等式的张量化

本章研究运输熵不等式与 Poincaré 不等式之间的关系。前者约束概率测度间的运输距离，后者约束函数的方差与梯度能量。在欧氏空间中，对平方成本的下确界卷积作小参数展开，可以由平方运输熵不等式导出 Poincaré 不等式，并与一次成本的结论作比较。

## 115.1 平方运输熵不等式的线性化

设 $\mu$ 为 $\mathbb R^d$ 上具有有限二阶矩的 Borel 概率测度，记 $\mu f=\int f\,d\mu$。若对一切有限二阶矩的概率测度 $\nu$ 有
$$
W_2(\nu,\mu)^2\le2C H(\nu|\mu)
$$
（$C>0$），称 $\mu$ 满足 $T_2(C)$。给定有界实值 $C^2$ 函数 $g$，其中 $g$、$\nabla g$、$\nabla^2g$ 均有界，令
$$
Q_C(\epsilon g)(x)=\inf_{y\in\mathbb R^d}
\left(\epsilon g(y)+\frac{|x-y|^2}{2C}\right).
$$
由于成本函数以二次阶增长，且 $g$ 有界连续，极小值能够取得，并且 $-\epsilon\|g\|_\infty\le Q_C(\epsilon g)(x)\le\epsilon\|g\|_\infty$（取 $y=x$ 得上界）。该函数有界且 Lipschitz：换元 $y=x+h$，每个被取下确界的函数可表示为 $\epsilon g(x+h)+|h|^2/(2C)$，具有共同的 Lipschitz 常数 $\epsilon\|\nabla g\|_\infty$（此处取 $\epsilon>0$），取下确界仍保持该常数上界。

对于任意耦合 $\pi$，逐点有 $Q_C(\epsilon g)(x)-\epsilon g(y)\le|x-y|^2/(2C)$。以 $\nu,\mu$ 为边际，对全体耦合取成本的下确界，
$$
\nu Q_C(\epsilon g)-\epsilon\mu g\le W_2(\nu,\mu)^2/(2C)\le H(\nu|\mu).
$$
定义概率测度 $d\nu=e^{Q_C(\epsilon g)}d\mu/(\mu e^{Q_C(\epsilon g)})$，由于密度有界，$\nu$ 仍有有限二阶矩。由密度公式 $H(\nu|\mu)=\nu Q_C(\epsilon g)-\log\mu e^{Q_C(\epsilon g)}$，将其代入上式，得到
$$
\log\mu\exp(Q_C(\epsilon g))\le\epsilon\mu g.
$$
此结论不要求 $\mu$ 的支撑为凸集或连通集，也不要求测度绝对连续；也不需要使用第113章所述运输对偶在非紧空间中的推广。

令 $L=\|\nabla g\|_\infty$、$B=\|\nabla^2g\|_\infty$（矩阵算子范数）。若 $x+h$ 是极小值点，与取值 $h=0$ 比较，
$$
\frac{|h|^2}{2C}\le\epsilon(g(x)-g(x+h))\le\epsilon L|h|,
$$
于是 $|h|\le2C\epsilon L$。Taylor 展开余项的绝对值不超过 $B|h|^2/2$，故在极小点
$$
\epsilon g(x+h)+\frac{|h|^2}{2C}
=\epsilon g(x)+\epsilon\nabla g(x)\cdot h+\frac{|h|^2}{2C}+O(\epsilon^3),
$$
且余项一致于 $x$。配方可得右侧二次部分的最小值为 $-C\epsilon^2|\nabla g(x)|^2/2$，得到一致下界。另一方面取 $h=-C\epsilon\nabla g(x)$，同一 Taylor 余项估计给出一致上界。因此
$$
Q_C(\epsilon g)(x)
=\epsilon g(x)-\frac{C\epsilon^2}{2}|\nabla g(x)|^2+O(\epsilon^3).
$$
将其代入指数函数并取对数（函数及余项一致有界），
$$
\begin{aligned}
\log\mu e^{Q_C(\epsilon g)}
&=\log\left(1+\epsilon\mu g+\frac{\epsilon^2}{2}\mu(g^2-C|\nabla g|^2)+O(\epsilon^3)\right)\\
&=\epsilon\mu g+\frac{\epsilon^2}{2}\left(\operatorname{Var}_\mu g-C\mu|\nabla g|^2\right)+O(\epsilon^3).
\end{aligned}
$$
与指数界比较，除以 $\epsilon^2/2$ 并令参数趋于零，得到
$$
\boxed{\operatorname{Var}_\mu g\le C\int|\nabla g|^2d\mu.}
$$
因此 $T_2(C)$ 蕴涵同常数的（采用环境空间梯度的）Poincaré 不等式。结论对任意支撑成立；在赋予测度相应的 Sobolev 结构后，可利用有关稠密性与闭性定理推广测试函数类。一般奇异测度的弱导数需另行定义。

## 115.2 对数 Sobolev 不等式的线性化与一次运输熵反例

记 $\operatorname{Ent}_\mu h=\mu(h\log h)-(\mu h)\log(\mu h)$，$h\ge0$。若满足对数 Sobolev 不等式 $\operatorname{Ent}_\mu(f^2)\le2C\mu|\nabla f|^2$，取 $f=1+\epsilon g$（具有上述有界一、二阶导数的有界 $g$，取 $\epsilon$ 使 $|\epsilon|\|g\|_\infty<1$），由 $u\log u$ 在 $1$ 附近的 Taylor 展开，得到
$$
\operatorname{Ent}_\mu((1+\epsilon g)^2)=2\epsilon^2\operatorname{Var}_\mu g+O(\epsilon^3).
$$
右侧梯度能量为 $2C\epsilon^2\mu|\nabla g|^2$。同样得到常数为 $C$ 的 Poincaré 不等式。因此两类不等式均蕴含该方差估计。

设 $C>0$ 且 $W_1(\nu,\mu)^2\le2C H(\nu|\mu)$ 对所有有限二阶矩的概率测度 $\nu$ 成立，在非紧空间中也可对任意有界 Lipschitz 函数 $g$ 直接得到第113章的中心化指数矩不等式。事实上令 $M(s)=\mu(e^{s(g-\mu g)})$，定义概率测度 $d\nu_s=e^{s(g-\mu g)}d\mu/M(s)$；它的密度有界，故仍有有限二阶矩。对任意耦合积分 Lipschitz 函数的差值并取下确界，有 $|\nu_s g-\mu g|\le\operatorname{Lip}(g)W_1(\nu_s,\mu)$。由相对熵定义及假设，
$$
\log M(s)=s(\nu_sg-\mu g)-H(\nu_s\mid\mu)
\le |s|\operatorname{Lip}(g) W_1(\nu_s,\mu)-\frac{W_1(\nu_s,\mu)^2}{2C}
\le \frac{C s^2\operatorname{Lip}(g)^2}{2}.
$$
在参数零处展开，仅得方差估计 $\operatorname{Var}_\mu g\le C\,\operatorname{Lip}(g)^2$，而非梯度能量的积分估计。例如，$\mu=(\delta_0+\delta_1)/2$ 在 $\mathbb R$ 上满足 $T_1(1/4)$：任意有限熵概率测度必集中于该两点，写 $\nu=(1-p)\delta_0+p\delta_1$，则 $W_1(\nu,\mu)=|p-1/2|$，且 $H(\nu|\mu)=p\log(2p)+(1-p)\log(2(1-p))\ge2(p-1/2)^2$（第113章；或由 $H(1/2)=H'(1/2)=0$、$H''(p)\ge4$ 积分后连续延至端点）。取 $g(x)=\cos(\pi x)$，有 $\operatorname{Var}_\mu g=1$，但 $g'(0)=g'(1)=0$，梯度能量为零。因此不存在有限的 Poincaré 常数。这里使用实函数的环境欧氏梯度；若改用离散梯度，则是另一不等式。

![余弦函数在两点测度质量点的水平切线](assets/figures/ch115-ambient-gradient-counterexample.svg)

图115.1　对两点测度，余弦函数在质量点 0、1 处分别取 1、−1，并具有零导数。因此方差为 1 而环境梯度能量为 0。

## 115.3 方差分解与 Poincaré 常数的张量化

本节仅假设 Poincaré 不等式成立。设各因子概率测度 $\mu_i$ 定义于 $\mathbb R^{d_i}$，在有界 $C^2$ 函数及其有界一、二阶导数类上满足常数 $C_i$ 的 Poincaré 不等式，$i=1,\ldots,n$。对两个独立因子及有界 $C^2$ 函数 $F(x,y)$，其一、二阶导数也有界，方差分解恒等式为
$$
\operatorname{Var}_{\mu_1\otimes\mu_2}F
=\int\operatorname{Var}_{\mu_1}(F(\cdot,y))d\mu_2(y)
+\operatorname{Var}_{\mu_2}\left(\int F(x,\cdot)d\mu_1(x)\right).
$$
第一项按 $\mu_1$ 的不等式控制，第二项按 $\mu_2$ 的不等式控制。由于一、二阶导数有界，平均后的函数可在积分号下作一、二阶微分（由有界导数与支配收敛），且平均后的函数及相应导数均有界；由 Jensen 不等式，
$$
\left|\nabla_y\int F(x,y)d\mu_1(x)\right|^2\le\int|\nabla_y F(x,y)|^2d\mu_1(x).
$$
因此对有限个因子归纳，得到如下各坐标分量的能量估计
$$
\operatorname{Var}_{\otimes_i\mu_i}F
\le\sum_{i=1}^n C_i\int|\nabla_i F|^2d(\otimes_j\mu_j)
\le\max_i C_i\int|\nabla F|^2d(\otimes_j\mu_j).
$$
取每个因子的最优常数 $C_i^*$（若不存在有限常数记为无穷）；选只依赖第 $i$ 块的测试函数，可知积测度的最优常数不小于 $C_i^*$，而上述证明给出相反方向的不等式。于是只要每个因子的最优常数有限，乘积的最优常数恰为 $\max_i C_i^*$。若某个因子的最优常数无穷，单坐标测试同样表明积测度无有限常数。此结论不要求各因子的最优常数由某个非恒定函数达到。

积测度的最优 Poincaré 常数与平方运输熵不等式的张量化常数具有相同的形式。这里的证明仅使用方差的正交分解和 Jensen 不等式，不需要运输熵假设。

## 115.4 光滑 Lipschitz 映射下的常数变换

若 $\mu$ 满足 Poincaré 不等式，常数为 $C$，$\Phi:\mathbb R^d\to\mathbb R^k$ 为 $C^2$ 映射，其一、二阶导数有界，并且 $\sup_x\|D\Phi(x)\|\le L$，则推前概率测度 $\eta=\Phi_\#\mu$ 的 Poincaré 常数不超过 $CL^2$。事实上，对测试函数 $g$，
$$
\operatorname{Var}_\eta g=\operatorname{Var}_\mu(g\circ\Phi)
\le C\int |D\Phi(x)^T\nabla g(\Phi(x))|^2d\mu(x)
\le CL^2\int|\nabla g|^2d\eta.
$$
由二阶链式法则，复合函数仍满足测试函数的一、二阶导数有界条件。在 $k=d$ 时，平移及非零标量缩放 $\Phi(x)=ax+b$ 有逆映射，分别应用不等式可知最优常数恰好乘以 $a^2$。下一章将由 Poincaré 不等式导出两级集中估计，并给出不满足高斯集中不等式的反例。

## 115.5 习题

<div data-mb-exercise="ch115-ex01">

不引用非紧空间的运输对偶，证明 $T_2(C)$ 对有界且一、二阶导数有界的实值 $g$ 及 $\epsilon>0$ 蕴涵 $\log\mu e^{Q_C(\epsilon g)}\le\epsilon\mu g$。

</div>
<div data-mb-exercise="ch115-ex02">

在第115.1节的测试函数类上证明下确界卷积关于 $\epsilon\downarrow0$ 的一致二阶展开，并从指数界推出与运输常数相同的 Poincaré 不等式。

</div>
<div data-mb-exercise="ch115-ex03">

计算对数 Sobolev 不等式中小参数扰动的熵展开；说明满足 $T_1(1/4)$ 的两点概率测度为何不存在有限的环境梯度 Poincaré 常数。

</div>
<div data-mb-exercise="ch115-ex04">

证明方差的二因子分解及 $n$ 因子张量化，包括存在有限最优常数时乘积最优常数的精确值。

</div>
<div data-mb-exercise="ch115-ex05">

证明光滑 Lipschitz 推前的 Poincaré 常数界与平移缩放的精确常数变换。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十五章)
