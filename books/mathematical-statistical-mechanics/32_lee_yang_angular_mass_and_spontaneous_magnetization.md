# 第三十二章　靠近零外场的零点，怎样累积成自发磁化

最靠近实轴的一个零点，可以像[第三十一章](31_zero_measures_and_field_analyticity.md)的例子那样不断逼近零外场，而极限磁化仍在零处连续。原因是一个零点只占 $1/N$ 的权重。要从零点读出自发磁化，应该先数一个小圆弧内的零点比例，再问弧长缩短时这个比例下降得多快。

## 32.1　角距离与正场磁化

沿用前两章有限铁磁 Ising 图的无量纲耦合和外场 $h$，以 $\rho_N$ 表示归一化 Lee–Yang 零点测度。用 $\theta=\arccos(\operatorname{Re}\zeta)\in[0,\pi]$ 表示单位圆点 $\zeta$ 到 $1$ 的角距离。设 $\rho_N$ 弱收敛到圆上的概率测度 $\rho$，记角距离的推前测度分别为 $\nu_N,\nu$。角距离映射连续，所以 $\nu_N$ 弱收敛到 $\nu$。记
$$
       A(t)=\nu([0,t]),\qquad A_N(t)=\nu_N([0,t]),\qquad 0\le t\le\pi .
$$
取 $s=2h>0$。把 (31.3) 的分子分母同乘 $e^s$，得到
$$
 \begin{aligned}
 K_s(\theta)&=\frac{\sinh s}{\cosh s-\cos\theta},\\
 m_N(h)&=\int_0^\pi K_s(\theta)\,d\nu_N(\theta),\qquad
 m(h)=\lim_{N\to\infty}m_N(h)=\int_0^\pi K_s(\theta)\,d\nu(\theta).
 \end{aligned}
 \tag{32.1}
$$
最后一步对每个固定 $h>0$ 成立，因为此时核在闭角区间上连续且有界。自旋取值在 $\{-1,1\}$，所以 $m_N(h)\le1$；核为正，故 $0\le m(h)\le1$。每个 $m_N(h)$ 随 $h$ 不减，因为导数是每点总磁化方差 (31.4 的证明中同样的求导公式适用于一般实场)。因此点态极限也不减，$m_+=\lim_{h\downarrow0}m(h)$ 存在。这是先取无限体积、再关掉正场的自发磁化；并不是每个有限体系均为零的 $m_N(0)$。

**命题 32.1（小弧质量至多线性）。** 对上述角测度，包括每个 $\nu_N$，有
$$
       A(t)\le\frac{\cosh t-\cos t}{\sinh t},
       \qquad 0<t\le\pi .
 \tag{32.2}
$$
特别地，$A(t)=O(t)$、$\nu(\{0\})=0$。

**证明。** 固定 $t>0$，在 (32.1) 取 $s=t$。若 $\theta\in[0,t]$，则 $\cos\theta\ge\cos t$，因此 $K_t(\theta)\ge \sinh t/(\cosh t-\cos t)$。角区间外的贡献非负，且 $m(t/2)\le1$，便得到上界。对 $m_N$ 作同样估计给 $A_N$ 的统一界。Taylor 展开给 $\cosh t-\cos t=t^2+O(t^6)$、$\sinh t=t+O(t^3)$；令 $t$ 下降到零即可。$\square$

核在 $\theta$ 与 $s$ 同阶时仍然很大；要算出磁化极限，需要把整段角区间都按 $s$ 缩放，不能只比较离原点最近的几个点。

## 32.2　幂律小弧质量的磁化渐近

以下积分估计只要求 $\nu$ 为 $[0,\pi]$ 上的概率测度，故也适合测试哪些假想零点分布违反 (32.2)。设 $0<\alpha<2$，且
$$
             \lim_{t\downarrow0}\frac{A(t)}{t^\alpha}=c
             \qquad(0\le c<\infty).
$$
用 $\mathcal M_s=\int_0^\pi K_s\,d\nu$。则
$$
   \lim_{s\downarrow0}s^{1-\alpha}\mathcal M_s
       =4c\int_0^\infty\frac{u^{\alpha+1}}{(1+u^2)^2}\,du
       =2c\alpha\int_0^\infty\frac{u^{\alpha-1}}{1+u^2}\,du .
 \tag{32.3}
$$
若 $c>0$，这给出首项大小；允许 $c=0$ 则得到对应的小 $o$ 估计。

**证明。** $K_s$ 随角距离下降。把 $K_s(\theta)$ 写成 $K_s(\pi)+\int_\theta^\pi (-K_s'(t))\,dt$，交换两个非负积分，得
$$
       \mathcal M_s=K_s(\pi)
          +\int_0^\pi A(t)
             \frac{\sinh s\sin t}{(\cosh s-\cos t)^2}\,dt .
 \tag{32.4}
$$
端点项 $K_s(\pi)=\tanh(s/2)$ 乘 $s^{1-\alpha}$ 后趋于零。其余令 $t=su$，把积函数在 $u>\pi/s$ 处补零。对每个 $u>0$，
$$
  s^{2-\alpha}A(su)\,
             \frac{\sinh s\sin(su)}{(\cosh s-\cos(su))^2}
       \longrightarrow 4c\frac{u^{\alpha+1}}{(1+u^2)^2}.
$$
由于极限存在且 $A\le1$，可取常数 $C$ 使整段 $A(t)\le Ct^\alpha$。对 $0<s\le1$，
$$
 \cosh s-\cos t
      \ge \frac{s^2}{2}+\frac{2t^2}{\pi^2},\qquad 0\le t\le\pi .
$$
这里 $1-\cos t=2\sin^2(t/2)$，并用 $\sin(t/2)\ge t/\pi$。再用 $\sin t\le t$、$\sinh s\le s\cosh 1$，缩放后的积函数由常数倍的 $u^{\alpha+1}/(1+u^2)^2$ 控制，在零和无穷两端都可积。控制收敛给第一个等式；对 $u^\alpha$ 与 $(1+u^2)^{-1}$ 分部积分，端点因 $0<\alpha<2$ 消失，给第二个等式。$\square$

## 32.3　线性角质量给出压力尖点

若 $A(t)=ct+o(t)$，在 (32.3) 取 $\alpha=1$，由 $\int_0^\infty (1+u^2)^{-1}\,du=\pi/2$ 得
$$
                          m_+=\pi c .
 \tag{32.5}
$$
特别地，若 $\rho$ 在 $1$ 附近有连续的角密度 $f(\theta)$（相对于有符号角的 Lebesgue 测度），则 $c=2f(0)$，所以 $m_+=2\pi f(0)$。采用圆周归一化均匀测度作参照时，密度要除去这个 $2\pi$ 因子。由 $m_+\le1$ 可知物理角质量若有线性系数，就有 $c\le 1/\pi$。若 $A(t)\sim ct^\alpha$ 且 $c>0$、$1<\alpha<2$，则 $m_+=0$，但 (32.3) 仍给出磁化衰减的分数幂。$0<\alpha<1$ 且 $c>0$ 不可能来自共同满足 (32.1) 的铁磁图列，因为磁化将无界。

如果再假设每点耦合和 $j_N$ 有限收敛，则 (31.2) 与 $\rho_N\rightharpoonup\rho$ 给出正场压力极限。每个实压力是 $1$-Lipschitz 的，因为 $|m_N|\le1$。于是 $p(h)$ 可连续延伸到零，且 $p_N(0)\to p(0)$：先用 $\lvert p_N(0)-p_N(h)\rvert\le h$，再令 $h\downarrow0$。对 $h>0$，有限体积有 $p_N(h)-p_N(0)=\int_0^h m_N(v)\,dv$；控制收敛得到
$$
          p(h)-p(0)=\int_0^h m(v)\,dv=m_+h+o(h).
$$
由自旋翻转，负场极限与正场偶对称。因此在 $c>0$ 的线性情形，$p(h)=p(0)+\pi c\,|h|+o(|h|)$，左右导数相差 $2\pi c$。

**例：把有缺口与无缺口的两部分混合。** 取角测度 $\nu=(1-q)\delta_\pi+q\,d\theta/\pi$，其中 $0\le q\le1$。在 $(0,\pi)$ 有 $A(t)=qt/\pi$。均匀角测度的 $K_s$ 积分恰为一：从圆盘内几何级数得到
$$
           K_s(\theta)=1+2\sum_{k\ge1}e^{-ks}\cos(k\theta),
$$
各非零余弦项在 $[0,\pi]$ 上积分为零，且级数绝对一致收敛。因此 $\mathcal M_s=q+(1-q)\tanh(s/2)$，与 (32.5) 的 $m_+=q$ 一致。均匀成分再小，只要固定为正，就会给零场右极限一个常数；反之，完全移走它后剩下的 $\delta_\pi$ 有缺口，磁化在零附近是线性的。这里是角测度层面的例子，不预设其对应哪一类铁磁图。

线性质量决定的是关场后是否还剩磁化。如果磁化已经趋零，还可问消失时是否有有限斜率，[下一章](33_zero_field_susceptibility_and_uniform_integrability.md)从同一个核回答这个问题。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1（核的两端）。** 从 (31.3) 推得 (32.1)，并求 $K_{2h}$ 在 $[0,\pi]$ 上的最大值及最小值，说明为什么 $h$ 很小时不能统一用一个常数控制核。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2（余弦扰动）。** 设 $d\nu(\theta)=(1+2a\cos\theta)\,d\theta/\pi$，$|a|\le1/2$。算出 $\mathcal M_s$、$A(t)$ 的线性系数与 $\mathcal M_{0+}$。哪些 $a$ 与磁化不超过一相容？

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3（线性质量之下）。** 只知道 $A(t)=o(t)$，并不知道它满足任何更高次的幂律。证明 $\mathcal M_s\to0$，写出这一结论为何不要求更强幂律。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4（有限卷的小弧约束）。** 对任意一列本章铁磁图，若某个角区间 $[0,t]$ 内至少有 $k$ 个零点（按重数），由 (32.2) 推出 $k/N$ 的限制，并给出对 $t\le1$ 的显式线性上界。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5（无幂律常数也可控制衰减）。** 若 $A(t)\le Ct^{1+\beta}$ 对小 $t$ 成立，其中 $0<\beta<1$，利用 (32.4) 证明 $\mathcal M_s=O(s^\beta)$；不假设 $A(t)/t^{1+\beta}$ 有极限。

</div>
