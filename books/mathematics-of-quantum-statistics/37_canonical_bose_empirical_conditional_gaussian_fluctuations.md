# 第三十七章　固定总粒子数的约束在中心极限尺度上 扣去多少占据涨落

上一章证明，在非临界参数范围内，任意固定有限个模式的正则占据近似独立，整体经验概率也有确定极限。但若放大到 $g^{-1/2}$ 级的随机涨落，所有模式之和被严格固定这一约束可能留下有限的协方差修正。本章用一维格点 Fourier 反演把总粒子数条件精确落实，证明一类有界加性占据统计的条件 Gaussian 极限，并给出空模式比例的显式方差。该结果不需要把条件总和本身近似为概率为正的连续事件。

## 37.1　未条件化的加性统计和二阶矩矩阵

沿用 (36.3)–(36.4)，有 $g$ 个独立几何变量 $X_i$，总和 $T_g=\sum_i X_i$、$\mathbb E T_g=N_g$。取一组可以随模式和 $g$ 变化的实函数 $f_{i,g}:\mathbb Z_{\ge0}\to\mathbb R$，假定存在统一上界 $|f_{i,g}(k)|\le M$。定义
$$
 U_i=f_{i,g}(X_i)-\mathbb E f_{i,g}(X_i),
 \qquad Y_i=X_i-\mathbb E X_i .
$$
所关心的未条件化归一化向量为
$$
 A_g=\frac1{\sqrt g}\sum_i U_i,\qquad
 B_g=\frac1{\sqrt g}\sum_i Y_i .
$$
假定三种平均二阶矩存在极限
$$
 \frac1g\sum_i\operatorname{Var}(U_i)\to a,\qquad
 \frac1g\sum_i\operatorname{Cov}(U_i,Y_i)\to b,\qquad
 \frac1g\sum_i\operatorname{Var}(Y_i)\to c>0.
 \tag{37.1}
$$
最后一个正性由 (36.4) 的方差下界确保（假定其极限存在）。$a,b,c$ 是实际协方差的极限，故 $a\ge0$、$ac-b^2\ge0$。由一致三阶绝对矩上界，任意固定实数 $t,v$ 下，
$$
 \mathbb E e^{i(tA_g+vB_g)}
 \longrightarrow
          \exp[-(a t^2+2btv+cv^2)/2].
 \tag{37.2}
$$
证明可对每个中心变量 $tU_i+vY_i$ 的缩放特征函数作 Taylor 展开，单项三阶误差为 $O(g^{-3/2})$，取对数再相加，使用 (37.1)，与引理36.1 原点处的证明类似。式 (37.2) 是通常联合中心极限的特征函数形式，然而 $T_g=N_g$ 即 $B_g=0$ 是概率趋零的格点事件，不能仅由二维弱收敛就在该事件上条件化。

## 37.2　控制联合特征函数的非中心格点频率

为处理这一问题，固定实数 $t$，对 $u\in[-\pi,\pi]$ 令
$$
 \Psi_g(t,u)=\mathbb E\exp\left[
       \frac{it}{\sqrt g}\sum_i U_i+iu\sum_iY_i\right].
$$
我们需要在整段 Fourier 周期上界定其积分，不只是固定缩放频率 $u=v/\sqrt g$。下面利用每个几何变量取 $0$ 与 $1$ 的概率都一致为正这一事实，而不需要知道 $f_{i,g}$ 的离散变化规律。

**引理37.1（联合格点特征函数的尾频界）。** 对任意固定 $t$，若 $u=v/\sqrt g\in[-\pi,\pi]$ 且 $|v|\ge4M|t|$，则
$$
 |\Psi_g(t,v/\sqrt g)|\le \exp(-c_0 v^2)
 \tag{37.3}
$$
其中 $c_0>0$ 仅依赖 $q_-,q_+$。其余频率可用平凡的模长上界一。

**证明。** 中心化平移只改变特征函数的相位。对单个因子令 $\xi=uX_i+t f_{i,g}(X_i)/\sqrt g$，取独立同分布的 $\xi'$，则
$|\mathbb E e^{i\xi}|^2=\mathbb E\cos(\xi-\xi')$。由于 $1-\cos$ 非负，在其期望中只保留 $(X_i,X_i')=(1,0),(0,1)$ 两种事件，得到
$$
 |\mathbb E e^{i\xi}|^2
 \le 1-2p_{0,i}p_{1,i}(1-\cos(u+\delta_i)),\quad
 \delta_i=\frac{t}{\sqrt g}\big(f_{i,g}(1)-f_{i,g}(0)\big),
$$
其中 $p_{0,i}=1-q_i,p_{1,i}=(1-q_i)q_i$，两者均有统一正下界。由给定 $|v|\ge4M|t|$ 有 $|\delta_i|\le |u|/2$。当 $|u|\le\pi$，$|u+\delta_i|$ 位于 $[|u|/2,3|u|/2]$，其距 $2\pi\mathbb Z$ 的距离至少为 $|u|/2$：若绝对值超过 $\pi$，距离为 $2\pi-|u+\delta_i|\ge2\pi-3|u|/2\ge |u|/2$。因此利用 $1-\cos w=2\sin^2(w/2)$ 及一个周期上的正弦线性下界，得到 $1-\cos(u+\delta_i)\ge C u^2$。用 $1-x\le e^{-x}$ 控制单因子平方，再乘所有 $g$ 个独立因子得 $|\Psi_g(t,u)|\le e^{-c_0g u^2}=e^{-c_0v^2}$，证毕。

这个界在 $t$ 固定时，除了一个有限的 $v$ 区间外都给 Gaussian 衰减，足以对换元后的 Fourier 积分使用支配收敛。

## 37.3　精确粒子数条件下的中心极限定理

**定理37.2（正则加性统计的 Gaussian 极限）。** 在 (37.1) 及前述条件下，正则占据向量 $K$ 满足
$$
 \frac1{\sqrt g}\sum_{i=1}^g
        [f_{i,g}(K_i)-\mathbb E f_{i,g}(X_i)]
 \ \Longrightarrow\
           \mathcal N\left(0,\ a-\frac{b^2}{c}\right).
 \tag{37.4}
$$
当右端方差为零时，解释为常数零的退化分布。中心化使用的是配平未条件化法的均值，并未假定每个正则边际在有限 $g$ 时有完全相同的均值。

**证明。** 由 (36.2) 左端的特征函数等于 $\mathbb E[e^{it A_g}\mid T_g=N_g]$。由于 $T_g-N_g$ 是整数，格点正交性给
$$
 \begin{split}
 \mathbb E[e^{it A_g};T_g=N_g]
   &=\frac1{2\pi}\int_{-\pi}^{\pi}\Psi_g(t,u)\,du,\\
 \mathbb P(T_g=N_g)&=\frac1{2\pi}\int_{-\pi}^{\pi}\Psi_g(0,u)\,du .
 \end{split}
$$
Fubini 合法，因为被积函数模长不超过一。分子分母都作 $v=u\sqrt g$ 换元，公共因子 $1/(2\pi\sqrt g)$ 消去。对固定 $t,v$，(37.2) 给 $\Psi_g(t,v/\sqrt g)\to\exp[-(at^2+2btv+cv^2)/2]$。引理37.1 对换元后 $[-\pi\sqrt g,\pi\sqrt g]$ 上的积分提供可积支配（固定区间 $|v|<4M|t|$ 内取一，其余取 Gaussian；区间外零延拓）。因此分子积分趋于
$$
 \int_{\mathbb R}e^{-(at^2+2btv+cv^2)/2}dv
 = e^{-(a-b^2/c)t^2/2}\sqrt{2\pi/c},
$$
最后一步为实平方配方，因 $c>0$ 合法。分母在 $t=0$ 时趋于 $\sqrt{2\pi/c}>0$。故条件特征函数的极限为 $e^{-(a-b^2/c)t^2/2}$。由特征函数连续性定理，得到 (37.4)。证毕。

方差中的 $b^2/c$ 是由与总粒子数统计线性相关的部分产生的扣除项。它等于从未条件化的加性统计中投影到总和涨落方向的极限方差：最小化二次式 $a-2b\lambda+c\lambda^2$ 的值恰为 $a-b^2/c$。然而本章的证明来自格点条件积分，而非直接假定有限系统服从连续 Gaussian 条件法。

对有限多个有界加性统计也有相应向量版本。令其未条件化协方差矩阵的极限为 $\Sigma$、与单个总粒子数方向的协方差列向量极限为 $\mathbf b$，总和方差极限为 $c$。对任一固定的实线性组合，仍是有界函数的加性统计并满足上述条件，所以用 Cramér–Wold 定理得条件向量极限为中心 Gaussian，协方差为 $\Sigma-\mathbf b\mathbf b^{\mathsf T}/c$。它是半正定的，且可能奇异。

## 37.4　例：空模式比例的涨落

对 $f_i(k)=\mathbf1_{\{k=0\}}$，单几何变量参数为 $q_i$。记 $p_{0,i}=1-q_i$，由几何均值，
$$
 \mathbb E f_i(X_i)=1-q_i,\qquad
 \operatorname{Var}(f_i(X_i))=q_i(1-q_i),\qquad
 \operatorname{Cov}(f_i(X_i),X_i)=-q_i.
$$
最后一式使用 $f_i(X_i)X_i\equiv0$，所以协方差等于 $-(1-q_i)q_i/(1-q_i)$。当参数经验测度趋于 $\eta$ 时，(37.1) 的极限存在且为
$$
 a=\int q(1-q)d\eta,\qquad b=-\int q\,d\eta,\qquad
 c=\int\frac{q}{(1-q)^2}\,d\eta .
$$
由定理37.2，正则空模式比例 $\widehat\pi_g(0)$ 满足
$$
 \sqrt g\left[\widehat\pi_g(0)-\frac1g\sum_i(1-q_i)\right]
 \Longrightarrow
 \mathcal N\left(0,\
   \int q(1-q)d\eta-
     \frac{(\int q\,d\eta)^2}{\int q/(1-q)^2d\eta}\right).
 \tag{37.5}
$$
如果所有参数 $q_i=q_g$，$q_g\to q\in(0,1)$，方差化为
$$
 q(1-q)-q(1-q)^2=q^2(1-q).
 \tag{37.6}
$$
当 $q=1/2$ 时为 $1/8$，比未条件化独立空指示的方差 $1/4$ 小一半。这就是虽然有限模式边际依独立几何律，但 $g$ 个模式整体涨落受到固定总粒子数的真实影响。一般参数经验律只要求弱收敛，未给误差速率，因此在 (37.5) 中不能自动将有限 $(1/g)\sum(1-q_i)$ 换成极限 $\int(1-q)\,d\eta$ 后仍声称极限均值为零；换中心须额外知道两者之差为 $o(g^{-1/2})$。

对于一般固定占据数 $k\ge0$，取 $f_i(x)=\mathbf1_{\{x=k\}}$ 可类似求出
$$
 \operatorname{Var}(f_i)=(1-q_i)q_i^k[1-(1-q_i)q_i^k],
 \quad
 \operatorname{Cov}(f_i,X_i)=(1-q_i)q_i^k
                       \left(k-\frac{q_i}{1-q_i}\right).
$$
这些关于 $q$ 连续的表达式与 (37.1)–(37.4) 给经验概率各固定分量及任意有限组分量的联合条件极限。它没有覆盖无限维经验过程的拓扑收敛，也不适用于第31至33章中出现参数趋近一的凝聚或近简并宏观占据窗口；那些问题的统一矩界和方差尺度都可能不同。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 用 Cauchy–Schwarz 或协方差矩阵的半正定性证明 $a-b^2/c\ge0$，并解释它是从协方差投影得到的残差方差。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 对 $f_i(k)=\mathbf1_{\{k=l\}}$，写出它的均值、方差及与 $X_i$ 的协方差，核对第37.4节的公式；取 $l=0$ 和共同参数 $q$ 恢复 (37.6)。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 在第36.3题的两类参数模型，求正则空模式比例的中心极限方差，并与未条件化独立模型的方差比较。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 当所有模式参数相同且趋于 $1/2$ 时，令 $f_1(k)=\mathbf1_{\{k=0\}}$、$f_2(k)=\mathbf1_{\{k=1\}}$。计算这两个经验比例的联合条件 Gaussian 极限的协方差矩阵。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 对共同参数 $q_g=N_g/(N_g+g)\to q\in(0,1)$ 的等能正则模型，直接用均匀组合计数求某一模式为空、两指定模式同时为空的精确概率。用它们求空模式比例方差乘 $g$ 的极限，核对 (37.6)。

</div>
