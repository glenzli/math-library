# 第十七章　垫片上的一小团热，在原地会保留多久

热迹把整张垫片的热核沿对角线积分，即使知道它怎样随时间增大，也不能断言每个点都有同样的数量级。这里从上章的分块平均估计出发，先把任何初始热量的峰值压住；随后在任意指定的点放一个小而平坦的热团，证明短时间内中心仍保留固定比例的温度。这两个方向结合起来，给出绝热边界下的逐点对角估计，并说明可以向对角线两侧伸多远。

## 17.1　从热演化得到连续核与统一上界

沿用[第十一章](11_neumann_spectrum_and_boundary_interlacing.md)的 Neumann 特征系 $(\lambda_j^N,\psi_j)$，取 $\lambda_1^N=0,\psi_1=1$。令 $P_t\psi_j=e^{-t\lambda_j^N}\psi_j$，按 $L^2$ 正交展开定义半群。它自伴，且保持常数 $1$。[第九章](09_fractal_heat_and_spectral_counting.md)由预解算子证明的 $0\le f\le1\Rightarrow0\le P_tf\le1$ 也适用于这里：能量测试空间改为 $\mathcal F$ 后，负部与越过 $1$ 的正部仍在测试空间中，逐边的截断不等式与谱极限完全相同。由线性及单调截断逼近，$\lvert P_tf\rvert\le P_t|f|$；再用自伴性和 $P_t1=1$，得到 $L^1$ 收缩。这里先对 $L^2$ 初值使用这些式子，因 $\mu$ 是概率测度，这些初值也属于 $L^1$。

设 $\alpha=\log3/\log5$、$r=3/5$。对 $U(t)=\|e^{-t}P_tf\|_2^2$ 在正时间作谱微分：
$$
U'(t)=-2E(e^{-t}P_tf)-2U(t).
$$
若 $f\ne0$，$U(t)>0$，且 $\|e^{-t}P_tf\|_1\le\|f\|_1$。由[第十六章](16_cell_averages_and_sharp_nash_scaling.md)的式（16.3）得
$$
U'(t)\le -\frac{2}{C_N}\,\frac{U(t)^{1+1/\alpha}}{\|f\|_1^{2/\alpha}}.
$$
对 $U^{-1/\alpha}$ 积分，丢掉初始时非负的项，就有 $U(t)\le C t^{-\alpha}\|f\|_1^2$。对 $0<t\le1$，复原 $e^{-t}$ 只改变常数。自伴性将 $L^1$ 到 $L^2$ 的界变成 $L^2$ 到 $L^\infty$ 的界：
$$
\|P_tf\|_\infty\le C t^{-\alpha/2}\|f\|_2,\qquad 0<t\le1.
\tag{17.1}
$$
正时间的谱乘子还给 $E(P_t f)\le (\sup_{\lambda\ge0}\lambda e^{-2t\lambda})\|f\|_2^2\le C t^{-1}\|f\|_2^2$，所以 $P_t f$ 有有限能量连续代表。概率测度全支撑，使式（17.1）的上界对连续代表每一点成立。

对 $s>0$，以 Riesz 表示记 $P_s f(x)=\langle k_s(x),f\rangle_2$。当 $s>1$ 时也可由半群性质用正的短时间界控制求值。第六章电阻差估计给
$$
\|k_s(x)-k_s(y)\|_2\le C s^{-1/2}R(x,y)^{1/2}.
\tag{17.2}
$$
故 $x\mapsto k_s(x)$ 在 $L^2$ 中连续。令
$$
p_t(x,y)=\langle k_{t/2}(x),k_{t/2}(y)\rangle_2.
$$
由自伴性和 $P_t=P_{t/2}P_{t/2}$，固定 $x$ 后这个连续函数就是 $P_{t/2}k_{t/2}(x)$ 在 $y$ 处的值，所以 $P_tf(x)=\int p_t(x,y)f(y)\,d\mu(y)$。内积给出对称和联合连续性；保正性及全支撑排除 $p_t(x,y)<0$，而对初值 $1$ 作用表明每行积分为 $1$。式（17.1）和 Cauchy–Schwarz 给
$$
0\le p_t(x,y)\le C t^{-\alpha}\qquad(0<t\le1).
\tag{17.3}
$$

## 17.2　一个平顶小热团给出对角下界

先估计短时间改掉了多少初值。对 $h\in\mathcal F$，谱展开及 $(1-e^{-u})^2\le u$、$(1-e^{-u})^2\le1$（$u\ge0$）给
$$
\|h-P_\tau h\|_2^2\le\tau E(h),\qquad E(h-P_\tau h)\le E(h).
$$
在第十六章的式（16.5）中选 $n=\lfloor\log_5(1/\tau)\rfloor$，使 $\tau\le5^{-n}<5\tau$。因为 $3^{n/2}\sqrt{\tau}\le r^{n/2}$ 且 $r^n=(5^{-n})^{1-\alpha}$，得到
$$
\|h-P_\tau h\|_\infty\le C\tau^{(1-\alpha)/2}E(h)^{1/2}
\qquad(0<\tau\le1).
\tag{17.4}
$$

给定任意 $x\in K$，选包含它的一块 $m$ 级胞元，在该胞元的三个角置值 $1$，$V_m$ 中剩余顶点置值 $0$，然后逐块作调和延拓，记函数为 $h_{m,x}$。它在所选胞元恒为 $1$，且全局 $0\le h_{m,x}\le1$。一个 $m$ 级顶点至多属于两个同级胞元：在一级内可以直接检查；如果它不在父块的角，只能在唯一父块内成为至多两子的公共角；如果它已经是父块的角，每个含它的父块只有一个子块含它。这个归纳说明，除指定胞元外，至多另有三个胞元的角出现 $1$。所以
$$
\|h_{m,x}\|_2^2\le 4\cdot3^{-m},\qquad
E(h_{m,x})=E_m(h_{m,x})\le 12 r^{-m}.
$$
第二式采用调和延拓的能量不变性，每个有非零角值的块至多三条边，每条未重标平方差至多 $1$。将其代进式（17.4），有一个固定 $\varepsilon\in(0,1/2)$，使 $0<\tau\le\varepsilon5^{-m}$ 就有 $P_\tau h_{m,x}(x)\ge1/2$。计算
$$
\frac12\le P_\tau h_{m,x}(x)
\le \|k_\tau(x)\|_2\|h_{m,x}\|_2
=\sqrt{p_{2\tau}(x,x)}\,\|h_{m,x}\|_2.
$$
故 $p_{2\tau}(x,x)\ge 3^m/16$。对 $0<t\le2\varepsilon$，取 $\tau=t/2$ 和满足 $\tau\le\varepsilon5^{-m}$ 的最大 $m\ge0$。这时 $5^m>\varepsilon/(5\tau)$，所以 $3^m=(5^m)^\alpha\ge c t^{-\alpha}$。对 $2\varepsilon<t\le1$，由 $\langle k_{t/2}(x),1\rangle=1$ 和 $\|1\|_2=1$，有 $p_t(x,x)\ge1$，可统一下界常数。因此
$$
c_0t^{-\alpha}\le p_t(x,x)\le C_0 t^{-\alpha}
\qquad(x\in K,\ 0<t\le1).
\tag{17.5}
$$

## 17.3　两点的电阻足够小时，仍能看见峰值

定义中只改变第二个内积向量，用式（17.1）和（17.2）得到
$$
|p_t(x,y)-p_t(x,x)|
\le C t^{-\alpha/2}\sqrt{R(x,y)/t}.
$$
因此存在固定 $c_1,c_2>0$，若 $0<t\le1$ 且 $R(x,y)\le c_1t^{1-\alpha}$，则
$$
p_t(x,y)\ge c_2t^{-\alpha}.
\tag{17.6}
$$
取 $c_1$ 使差值上界不超过对角下界的一半即可。到此只得到全空间上界和电阻近对角下界，没有对远距离给出尖锐衰减率。用完整的跨尺度扩散估计研究垫片上的热核，是 [Barlow 与 Perkins 的经典论文](https://link.springer.com/article/10.1007/BF00318785)所处理的问题；本文这里的证明只用本册的紧垫片能量、质量和谱。边界也不能混用：Dirichlet 核在被固定的外角上恒为零，没有式（17.5）这种直到外角的统一正下界。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 证明固定 $t>0$ 时 $\sum_j e^{-t\lambda_j^N}\psi_j(x)\psi_j(y)$ 一致绝对收敛，并等于这里定义的 $p_t(x,y)$。提示：把尾项的一半时间留给一个依赖 $\lambda_{N+1}^N$ 的因子。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 证明 Neumann 核在大时间时一致趋于 $1$，给出 $t\ge1$ 时误差的一个指数上界，指数用第一正频率 $\lambda_2^N$ 表示。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 若 $x,y$ 共属一个 $m$ 级胞元，利用第六章的电阻振幅估计和式（17.6），找出与 $m$ 无关的整数 $j\ge0$，使 $t=5^{j-m}\le1$ 时能保证 $p_t(x,y)\ge c_2t^{-\alpha}$。说明为何不直接把 $j$ 固定为 $0$。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 对零边值 Dirichlet 半群，说明 $L^1$ 收缩如何从 $P_t^D1\le1$ 来，而不需要等号。判断式（17.3）的上界与式（17.5）的全点下界哪一部分还能成立。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 反过来假设已知式（17.3），证明 $0<t\le1$ 时 $\|f\|_2^2\le t E(f)+C t^{-\alpha}\|f\|_1^2$。再选 $t=5^{-m}$ 比较它和式（16.2）中的两个幂次，不要求常数相等。

</div>
