# 第四十章　有限候位的队列，多久才忘掉最初的人数

一台服务台有固定的候位上限，初始队列却可能是空的，也可能排满。平稳分布早就能从到达与服务的比率写出，可那张分布不告诉我们一次实验应观察多长。尤其在到达和服务差不多一样快时，人群在空队和满队之间来回走，很久才忘记起点。本章把人数链的生成矩阵拆成它在相邻队长之间的差，消去一个平稳方向，就能用正弦波算出全部非零松弛率。随后还要比较两件事：最慢模态衰减多快，以及从最坏位置真的需要等多久。

## 40.1 先把平稳分布吸进坐标

用[第三章](03_birth_death_capacity.md)的 $M/M/1/K$，设 $K\ge1$，到达率 $\lambda>0$，服务率 $\mu>0$。状态 $i=0,\ldots,K$ 记系统人数（含正在服务的）。在端点，空队不完成服务、满队拒绝新到达，故生成元 $Q$ 只有正的相邻跳率 $q_{i,i+1}=\lambda$、$q_{i+1,i}=\mu$（$0\le i<K$）。其余非对角元为零，对角元保证每行和零。记 $\rho=\lambda/\mu$，$\pi_i=\rho^i/\sum_{r=0}^K\rho^r$，$D=\operatorname{diag}(\pi_0,\ldots,\pi_K)$。

**引理 40.1（边差分解）。** 在实 Euclidean 坐标中，$S=D^{1/2}(-Q)D^{-1/2}$ 对称且
$$
 S=B^{\mathsf T}B,\qquad
 (Bv)_i=\sqrt\lambda\,v_i-\sqrt\mu\,v_{i+1}\quad(0\le i<K).
 \tag{40.1}
$$
它的核由 $(\sqrt{\pi_i})_{i=0}^K$ 张成，所有正特征值与 $BB^{\mathsf T}$ 的特征值相同。

**证明。** 左右乘后，$S$ 的相邻非对角元均为 $-\sqrt{\lambda\mu}$；对角元在零为 $\lambda$、在 $K$ 为 $\mu$，中间为和。这正是 $B^{\mathsf T}B$。$Bv=0$ 逐邻点给 $v_{i+1}=\sqrt\rho\,v_i$，故核为所述一维方向。非零特征值的对应来自 $B(B^{\mathsf T}B)=(BB^{\mathsf T})B$，反向用 $B^{\mathsf T}$；在正特征空间中这两个线性变换都无核，互为相差一个非零倍数的逆。

这样做的好处不是只说明 $S$ 为半正定，而是换成边之后，首尾的对角元都与中间相同了。边空间有 $K$ 个格点，外侧可补两个零，故可以直接用有零端点的离散正弦。

## 40.2 正弦给全部衰减率，原链还要换回权重

记 $m=K+1$、$\theta_j=j\pi/m$（$j=1,\ldots,K$），此处 $\theta_j$ 里的 $\pi$ 是圆周率。边空间坐标 $i=0,\ldots,K-1$，定义
$$
 u_j(i)=\sqrt{2/m}\,\sin((i+1)\theta_j),\qquad
 \gamma_j=\lambda+\mu-2\sqrt{\lambda\mu}\cos\theta_j.
$$

**定理 40.2（有限队的谱和转移式）。** $-Q$ 的特征值为 $0,\gamma_1,\ldots,\gamma_K$。令 $v_j=B^{\mathsf T}u_j/\sqrt{\gamma_j}$、$\phi_j(i)=v_j(i)/\sqrt{\pi_i}$，则对任意 $t\ge0$
$$
 P_t(i,k)=\pi_k\left[1+\sum_{j=1}^K e^{-\gamma_j t}\phi_j(i)\phi_j(k)\right].
 \tag{40.2}
$$

**证明。** $BB^{\mathsf T}$ 的对角元均为 $\lambda+\mu$，相邻非对角元为 $-\sqrt{\lambda\mu}$。把正弦向量在 $i=-1$ 和 $i=K$ 扩展为零，逐行用 $\sin(x+\theta)+\sin(x-\theta)=2\sin(x)\cos\theta$，得到特征方程。不同 $j$ 的 $\cos\theta_j$ 严格不同，故对称矩阵的这些向量正交。用 $\sin^2(r\theta_j)=(1-\cos(2r\theta_j))/2$ 的等角求和，平方和为 $m/2$，因此所写 $u_j$ 已归一。由引理和 $\langle B^{\mathsf T}u_j,B^{\mathsf T}u_\ell\rangle=u_j^{\mathsf T}BB^{\mathsf T}u_\ell$，$v_j$ 加上 $\sqrt\pi$ 为标准正交基。把 $e^{-tS}$ 的谱分解左乘 $D^{-1/2}$、右乘 $D^{1/2}$，得到（40.2）。有限时的检验是 $P_0$ 为单位矩阵，长时间除常数外全衰减。

## 40.3 谱隙是一个速率，不是所有起点的混合时间

对两个分布写 $\|\alpha-\pi\|_{\mathrm{TV}}=\tfrac12\sum_k|\alpha_k-\pi_k|$，以及 $\chi^2(\alpha,\pi)=\sum_k(\alpha_k-\pi_k)^2/\pi_k$。由（40.2）与加权正交性，
$$
 \chi^2(P_t(i,\cdot),\pi)=\sum_{j=1}^K e^{-2\gamma_jt}\phi_j(i)^2,\qquad
 \|P_t(i,\cdot)-\pi\|_{\mathrm{TV}}\le
      \tfrac12 e^{-\gamma_1t}\sqrt{\pi_i^{-1}-1}.
 \tag{40.3}
$$
这里恰用 $t=0$ 时的 $\chi^2$ 值等于 $\pi_i^{-1}-1$。反向，在任意起点以 $\phi_1/\|\phi_1\|_\infty$ 作有界测试，因其平稳均值为零，给
$$
 \|P_t(i,\cdot)-\pi\|_{\mathrm{TV}}\ge
       \frac{|\phi_1(i)|}{2\|\phi_1\|_\infty}e^{-\gamma_1 t}.
 \tag{40.4}
$$
若该起点恰在第一模态的节点，此下界是零，不妨碍第二模态开始衰减。取最坏起点时，可选使分子等于最大值的位置。

**例题 40.3（到达和服务等快）。** 若 $\lambda=\mu=a$，则 $\pi_i=1/m$，$\gamma_j=4a\sin^2(\theta_j/2)$。把 $u_j$ 的相邻两个正弦相减，再除以 $\sqrt{\gamma_j}$，得
$$
 \phi_j(i)=\sqrt2\cos((i+\tfrac12)\theta_j),\qquad
 \gamma_1\sim a\pi^2/m^2.
 \tag{40.5}
$$
朴素地用（40.3）的初始因子 $\sqrt{m-1}$，在衰减时间上会多出一个对数。保留整份谱和才看到这一项不需要：对 $j\le K$，$2\sin(j\pi/(2m))\ge2j/m$。故在 $t=cm^2/a$ 时（$c>0$），有
$$
 \max_i\|P_t(i,\cdot)-\pi\|_{\mathrm{TV}}
   \le \frac12\left(2\sum_{j=1}^{\infty}e^{-8c j^2}\right)^{1/2}.
$$
右边随 $c$ 增大而趋零，且与容量不再挂钩。式（40.4）又排除比 $m^2/a$ 小得多的最坏起点混合时间。相反，固定 $\lambda\ne\mu$ 时谱隙趋于正数 $(\sqrt\lambda-\sqrt\mu)^2$，但罕见起点的平稳权重小，不能据此声称从任何起点都在常数时间内混匀。

## 40.4 小结：从差分到模态，再回到实际人数

正弦是在相邻队长的边空间上取零端点；原队长上的模态要用 $B^{\mathsf T}$ 送回去，等速时于是得到余弦。若忽略这一步，会把原链两端错当成吸收态。[下一章](41_near_critical_finite_buffer_reflected_heat_kernel.md)在容量变大、比率略离开一时追踪这些模态，读出在两个反射端点间运动的连续极限。

## 习题

[查看本章题解](SOLUTIONS.md#第四十章)

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** $K=1$ 时，从空队起步，求时刻 $t$ 的满队概率和到平稳分布的总变差距离。核对其衰减指数与定理 40.2 相同。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 对 $K=2,\lambda=2,\mu=1$，求两个正特征值和 $P_t(0,0)$。在 $t=0$ 及 $t\to\infty$ 时检验你的式子。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 等速且 $m=K+1$ 为不小于三的奇数。从中间人数 $(m-1)/2$ 出发，哪个模态决定长时间的最慢非零项？求此起点的 $\chi^2$ 距离的首项。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 固定 $\lambda>\mu$，从空队起步。令 $t_K=K/(4\lambda)$，证明 $K\to\infty$ 时，$P_{t_K}(0,\cdot)$ 到 $\pi$ 的总变差趋一。为什么这不和谱隙有正极限矛盾？

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 等速 $a$ 时，定义最坏总变差首次不超过 $1/4$ 的时刻为 $t_{\rm mix}$。用本章上下界给一个对所有 $m\ge2$ 成立的 $m^2/a$ 的常数倍夹逼。

</div>
