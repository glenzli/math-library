# 第三十章　冗余小波先阈值再合成，为什么未必解了分析范数优化

正交基中，软阈值有两个等价解释：把每个系数独立地收缩，再变回信号；或直接在信号空间最小化平方保真项加系数绝对值惩罚。循环平均产生冗余 Parseval 框架后，范数恒等式仍成立，但并非每组系数都对应一个信号。先对所有坐标各自阈值，有时会走出可表示的系数子空间。这里把两种操作并排写成精确问题，给一个只需两维系数的反例，再提供一个不需要预知最优值的可核验证书。

## 30.1　等距但不满射，丢掉的是可行性

设 $A$ 为实矩阵，满足 $A^\mathsf T A=I$；例如[第二十九章](29_cycle_spinning_and_shift_equivariant_denoising.md)的全部相位分析。取 $\lambda\ge0$，比较
$$
 \begin{aligned}
 x_{\rm shr}
   &=A^\mathsf T\operatorname{soft}_\lambda(Ay),\\
 x_*&=\arg\min_x\left\{\tfrac12\|x-y\|^2+\lambda\|Ax\|_1\right\}.
 \end{aligned}
\tag{30.1}
$$
第二个问题有唯一极小点，因为二次项强凸且控制无穷远。令 $R=\operatorname{ran}A$，$z=Ax$。由于 $A$ 保范数，第二个问题严格等价于
$$
        \min_{z\in R}\left\{\tfrac12\|z-Ay\|^2+\lambda\|z\|_1\right\}.
\tag{30.2}
$$
忽略 $z\in R$ 时，解才是逐项软阈值。若阈值后的向量确在 $R$ 中，它同时也解受约束问题，两种操作相同。若走出了 $R$，先做无约束收缩再合成，相当于在系数空间先收缩后正交投影到 $R$；后者没有义务是 (30.2) 的最优点。

例如取信号空间为实直线，$A=(\sqrt3/2,1/2)^\mathsf T$，$\lambda=1$ 且 $y=3/2$。$Ay$ 的第一项超过一，第二项是 $3/4$。因此
$$
 x_{\rm shr}=9/8-\sqrt3/2,\qquad
 x_*=3/2-(\sqrt3+1)/2=1-\sqrt3/2.
\tag{30.3}
$$
第二式用的是一维惩罚 $\|Ax\|_1=((\sqrt3+1)/2)|x|$。两个结果相差 $1/8$，并不是同一个操作的两种写法。

## 30.2　把分析近端写成一个有证书的投影

记 $F(x)=\tfrac12\|x-y\|^2+\lambda\|Ax\|_1$。令 $C=\{A^\mathsf T b:\|b\|_\infty\le\lambda\}$，它是一个紧凸集合，且 $\lambda\|Ax\|_1=\max_{c\in C}\langle c,x\rangle$。

**定理 30.1（投影及可算的最优性缺口）。** 若 $c_*=\Pi_C y$ 为到 $C$ 的欧氏投影，则 $x_*=y-c_*$。对于任何 $\|b\|_\infty\le\lambda$，记
$$
       d(b)=\langle A^\mathsf T b,y\rangle-\tfrac12\|A^\mathsf T b\|^2 .
$$
有 $d(b)\le F(x_*)$，且
$$
 F(x)-d(b)=\tfrac12\|x-y+A^\mathsf T b\|^2+
                   \lambda\|Ax\|_1-b^\mathsf T Ax.
\tag{30.4}
$$
右侧两项均非负。恰当 $x=y-A^\mathsf T b$ 且每个非零的 $(Ax)_i$ 都有 $b_i=\lambda\operatorname{sgn}((Ax)_i)$ 时，缺口为零。

**证明。** 在 $\|b\|_\infty\le\lambda$ 下，每项 $b_i(Ax)_i\le\lambda|(Ax)_i|$，这既给出第二项的正性也给出其取等条件；第一项来自对二次项配方。由 (30.4)，$d(b)\le F(x)$ 对任意 $x$ 成立。再用凸集投影条件 $\langle y-c_*,c-c_*\rangle\le0$ 对任意 $c\in C$ 成立，得到 $c_*$ 正好在 $x=y-c_*$ 处实现该支撑函数的最大值。取一个 $b$ 使 $A^\mathsf T b=c_*$，则两笔缺口都为零，故该 $x$ 最优。反向的零缺口条件也已从两项分别给出。$\square$

逐项收缩再合成对应 $b_0=Ay-\operatorname{soft}_\lambda(Ay)=\operatorname{clip}_{[-\lambda,\lambda]}(Ay)$，故 $x_{\rm shr}=y-A^\mathsf T b_0$。此候选已经使 (30.4) 的第一项为零，剩下只需检查在重建结果的系数上，截断读数能否提供正确的符号证书。若不匹配，就不是分析问题的精确解：因为 $x_{\rm shr}$ 若等于 $x_*$，则 $A^\mathsf T b_0=c_*$，投影的支撑条件必使第二项也为零。

## 30.3　两种操作不同，但收缩后的合成仍是稳定的

**命题 30.2（框架收缩的坚定非扩张性）。** 记 $R_\lambda(y)=A^\mathsf T\operatorname{soft}_\lambda(Ay)$，则
$$
 \|R_\lambda(y)-R_\lambda(z)\|^2
 \le \langle R_\lambda(y)-R_\lambda(z),y-z\rangle .
\tag{30.5}
$$

**证明。** 标量软阈值非减且 1-Lipschitz；对任意两个实数，软阈值之差和原差同号，且绝对值不大于原差，所以其平方不大于两差的乘积。逐项加总得同样向量不等式。再用 $\|A^\mathsf T w\|\le\|w\|$ 及伴随关系，将系数差合成至信号空间，就得到 (30.5)。$\square$

由 Cauchy–Schwarz 可知，输入误差的范数不会被这一操作放大。但稳定性和精确地解哪个优化目标，是不同的问题。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　正交基为什么没有这个歧义？** 当 $A$ 是方阵且正交，直接从系数问题证明两种解相同。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　核对只有一个信号自由度的反例。** 对 (30.3) 计算两种收缩结果，验证软阈值后系数不在 $R$ 内，并比较结果的差。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　冗余本身也不强制出现差别。** 若实直线的分析矩阵改成 $A=(1/\sqrt2,1/\sqrt2)^\mathsf T$，证明对所有 $y$ 和 $\lambda$ 两种操作都一致。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　不用再解一次，如何发现候选不最优？** 对 (30.3) 的 $x_{\rm shr}$ 和 $b_0=\operatorname{clip}_{[-1,1]}(Ay)$，用 (30.4) 计算缺口，并指出哪个符号条件不满足。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　缺口还能限制信号误差。** 证明对任意候选 $x$ 和任意可行 $b$，
$$
          \tfrac12\|x-x_*\|^2\le F(x)-d(b).
$$
要求使用强凸性或用一个最优证书直接配方。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
