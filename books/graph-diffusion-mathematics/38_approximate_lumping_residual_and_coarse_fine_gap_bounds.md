# 第三十八章　分块 Markov 性只有近似成立时，怎样认证块动力学误差与完整谱隙

上一章给出精确合并的充要条件：在每个块内部，所有状态对下一块的总转移概率必须相同。但在一般分块中，这些概率虽可能很接近，却未必完全一样。我们仍可以利用可逆结构测量偏离精确合并的算子残量，直接控制有限时刻的块常值动力学误差，并利用粗、细两个正交子空间上的 Dirichlet 型与相互耦合，给完整谱隙一个可计算的下界。本章的结论全部针对有限可逆转移矩阵，不假设时间序列上的观测已经是 Markov 的。

## 38.1　由逐块转移差构造残量

沿用上一章的 $P,\pi,J,E,\Pi,\bar P$ 以及块平均空间 $H_c$、细空间 $H_f$。精确合并条件为 $PJ=J\bar P$，定义残量算子
$$
 B=(I-\Pi)PJ=PJ-J\bar P:\overline H\to H_f,\qquad
 \epsilon=\|B\|_{\bar\pi\to\pi}.
 \tag{38.1}
$$
$I-\Pi$ 将块常值部分去除，故残量恰是一次转移后从粗函数产生的块内变化；$B=0$ 等价于精确合并。逐节点表达为
$$
 (Bg)(x)=\sum_{b=1}^m\big[p_x(b)-\bar P_{ab}\big]g(b),
               \qquad x\in V_a.
 \tag{38.2}
$$

**命题 38.1（可计算的平方残量证书）。** 有
$$
 \epsilon^2\le
 \Xi:=\sum_{a=1}^m\sum_{x\in V_a}\pi_x
           \sum_{b=1}^m
           \frac{[p_x(b)-\bar P_{ab}]^2}{\bar\pi_b}.
 \tag{38.3}
$$
其中 $\Xi$ 恰为 $B$ 关于两加权 Hilbert 空间的 Hilbert–Schmidt 范数平方。

**证明。** 对 (38.2) 应用带权 Cauchy–Schwarz：
$$
 |(Bg)(x)|^2
 \le\left(\sum_b\frac{[p_x(b)-\bar P_{ab}]^2}{\bar\pi_b}\right)
               \sum_b\bar\pi_b g(b)^2 .
$$
再乘 $\pi_x$、求和，得 $\|Bg\|_\pi^2\le\Xi\|g\|_{\bar\pi}^2$，所以算子范数界成立。另一方面粗空间的一组标准正交基为 $u_b(a)=\mathbf1_{\{a=b\}}/\sqrt{\bar\pi_b}$。直接由 (38.2) 写出 $\sum_b\|B u_b\|_\pi^2$，恰为 (38.3) 中的 $\Xi$，证明 Hilbert–Schmidt 表达。证毕。

这个证书考虑所有原状态与目标粗块的概率差及平稳权重。局部概率差较小通常有助于减小残量，但若某些目标块的平稳质量 $\bar\pi_b$ 很小，相同的绝对差可能产生更大的归一化影响，因此不能只报告未经加权规范的最大概率差。

## 38.2　有限时刻的粗动力学误差

我们比较两个确定的函数演化：先提升粗函数再走原链的 $P^kJg$，以及先走粗链再提升的 $J\bar P^kg$。这不需要也不主张任一观测块过程本身严格为 Markov。

**定理 38.2（残量的时间传播）。** 对整数 $k\ge0$，
$$
 \|P^kJ-J\bar P^k\|_{\bar\pi\to\pi}\le k\epsilon,
 \qquad
 \|EP^kJ-\bar P^k\|_{\bar\pi\to\bar\pi}\le k\epsilon.
 \tag{38.4}
$$

**证明。** 对 $k\ge1$，逐项望远镜得到精确恒等式
$$
 P^kJ-J\bar P^k
 =\sum_{j=0}^{k-1}P^{k-1-j}(PJ-J\bar P)\bar P^j .
 \tag{38.5}
$$
可直接展开相邻项验证，也可用归纳法。由于 $P,\bar P$ 都是平稳加权 $L^2$ 空间上的收缩映射，全部非负整数幂的范数至多一；中间因子是 $B$，故每一项范数至多 $\epsilon$，得到第一个界。$k=0$ 时两算子相等。再左乘 $E$，用 $\|E\|\le1,EJ=I$ 得第二个界。证毕。

如果只比较块均值，第二个误差界还可以利用一次残量完全落在 $H_f$ 来改进。

**命题 38.3（块均值的二阶残量界）。** 在本章的可逆假设下，
$$
 \|EP^kJ-\bar P^k\|_{\bar\pi\to\bar\pi}
           \le \frac{k(k-1)}2\epsilon^2 .
 \tag{38.6}
$$

**证明。** 因 $P$ 自伴，$J^*=E$，第二种残量 $EP-\bar PE$ 等于 $B^*$：$B=PJ-J\bar P$，且 $\bar P$ 自伴，所以取伴随即得。渐进误差的第一界给对任意 $\ell\ge0$，
$$
 \|EP^\ell-\bar P^\ell E\|
 =\|(P^\ell J-J\bar P^\ell)^*\|\le\ell\epsilon .
$$
由于 $EB=0$，有
$EP^\ell B=(EP^\ell-\bar P^\ell E)B$，
故其范数至多 $\ell\epsilon^2$。对 (38.5) 左乘 $E$，并在第 $j$ 项取 $\ell=k-1-j$，再求和得到 $\epsilon^2\sum_{j=0}^{k-1}(k-1-j)=k(k-1)\epsilon^2/2$。证毕。

特别在 $k=1$ 时粗均值本来就完全等于压缩链，(38.6) 给误差零；在 $k=2$ 时，直接计算还得到
$$
 EP^2J-\bar P^2=B^*B,
 \tag{38.7}
$$
因为 $PJ=J\bar P+B$、$J^*B=0$，且 $EP^2J=(PJ)^*(PJ)$。所以二步块平均误差的范数恰为 $\epsilon^2$，说明此处二阶残量确实是自然尺度。适用时可取 (38.4)、(38.6) 的较小者；然而这两个界都是有限时间误差证书，并未自动保证无限长时间的统一小误差。

## 38.3　粗空间和细空间的完整算子分解

令 $A=I-P$，$\bar A=I-\bar P$。在 $H_c\oplus H_f$ 的正交分解中，利用 $J$ 将 $H_c$ 等距识别为 $\overline H$，定义
$$
 A_f=(I-\Pi)A|_{H_f}:H_f\to H_f .
$$
它为自伴半正定压缩。由 $E A J=I-\bar P$、$(I-\Pi)AJ=-B$，
$$
 A\ \longleftrightarrow\
 \begin{pmatrix}\bar A&-B^*\\-B&A_f\end{pmatrix}.
 \tag{38.8}
$$
其中 $B$ 消去粗常数函数，因为 $PJ\mathbf1=J\mathbf1$ 且 $\bar P\mathbf1=\mathbf1$。故在原零均值空间上，分块限制为粗零均值空间与完整细空间的正交直和。

设粗谱隙 $\gamma_c>0$ 由 $\bar A$ 在粗零均值空间的最小特征值给出。假设 $H_f\ne\{0\}$，令
$$
 \gamma_f=\min_{\substack{h\in H_f\\\|h\|_\pi=1}}
                     \langle h,A_f h\rangle_\pi>0.
 \tag{38.9}
$$
严格正因为 $H_f$ 与全局常数正交，且原链不可约（原 $A$ 的唯一零模为常数）。这两个量都可由各自的压缩算子求证，而不是直接把未经校验的块内链谱隙当作 $\gamma_f$。

**定理 38.4（粗细耦合的谱隙证书）。** 设已知
$\gamma_c\ge a>0$、$\gamma_f\ge b>0$、$\|B\|\le e$。则原链谱隙 $\gamma$ 满足
$$
 \gamma\ge
 \max\left\{0,\frac{a+b}{2}-
             \sqrt{\left(\frac{a-b}{2}\right)^2+e^2}\right\}.
 \tag{38.10}
$$
当 $e^2<ab$，该证书给严格正的明确下界。若 $B=0$，精确谱隙为 $\min(\gamma_c,\gamma_f)$。

**证明。** 对任意全局均值为零的原函数，作正交分解 $f=Jg+h$（$g=Ef$ 的粗均值也为零，$h\in H_f$）。由 (38.8)，
$$
 \begin{aligned}
 \langle f,Af\rangle_\pi
 &=\langle g,\bar A g\rangle_{\bar\pi}
      +\langle h,A_fh\rangle_\pi-2\langle Bg,h\rangle_\pi\\
 &\ge a\|g\|_{\bar\pi}^2+b\|h\|_\pi^2
                  -2e\|g\|_{\bar\pi}\|h\|_\pi .
 \end{aligned}
$$
记 $u=\|g\|_{\bar\pi},v=\|h\|_\pi$。右侧是矩阵 $\begin{pmatrix}a&-e\\-e&b\end{pmatrix}$ 在向量 $(u,v)$ 上的二次型，至少为其最小特征值乘 $(u^2+v^2)=\|f\|_\pi^2$。最小特征值为 (38.10) 中根式表达，若为负仍可结合 $A\ge0$ 取零。若 $e^2<ab$，该二阶矩阵正定（迹正、行列式正），所以最小值严格正。若 $B=0$，原算子恰关于粗细分解块对角，非零谱隙为两个空间最小非零特征值中较小者。证毕。

若每个块都只包含一个原状态，即 $H_f=\{0\}$，则粗链只是原链的重编号，谱完全相同；此时无需定义细空间上的最小特征值。若 $e^2\ge ab$，(38.10) 仅可能给零下界，不代表真实谱隙为零，而是还不够精确地掌握耦合或内部型。

## 38.4　非精确三节点分块的全部数值

沿用上一章习题的三节点链
$$
 P=\begin{pmatrix}3/4&1/4&0\\1/4&1/2&1/4\\0&1/4&3/4\end{pmatrix},
 \qquad \pi_x=1/3 ,
$$
块为 $\{1,2\}$ 与 $\{3\}$。两个粗质量 $2/3,1/3$，转移矩阵为
$$
 \bar P=\begin{pmatrix}7/8&1/8\\1/4&3/4\end{pmatrix},
$$
故 $\gamma_c=1/8+1/4=3/8$。由 (38.2)，
$$
 Bg=\tfrac18(g(1)-g(2))(1,-1,0)^{\mathsf T}.
$$
这里 $g(1),g(2)$ 指两个粗块的值。残量秩一，故其算子范数平方与 Hilbert–Schmidt 范数平方相同；用 (38.3)，前两个状态的两块概率差均为 $\pm1/8$，第三状态的差为零，得到
$$
 \epsilon^2=\Xi
  =2\cdot\tfrac13\cdot\tfrac1{64}
                      \left(\tfrac32+3\right)=\tfrac3{64}.
$$
细空间由 $h=(1,-1,0)$ 张成，算 $\langle h,Ah\rangle_\pi/\|h\|_\pi^2=5/8$，故 $\gamma_f=5/8$。代入 (38.10) 的准确三个块量，
$$
 \gamma\ge\frac12-\sqrt{\frac1{64}+\frac3{64}}=\frac14 .
$$
原 $A=I-P=\frac14\begin{pmatrix}1&-1&0\\-1&2&-1\\0&-1&1\end{pmatrix}$ 的谱为 $0,1/4,3/4$，所以本例中下界恰达到真实谱隙。注意粗链谱隙 $3/8$ 比原谱隙更大，若只分析粗链会高估收敛速度；残量与细空间型联合的下界恰能识别失去的部分。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　精确合并的残量。** 若每块内的总转移概率 $p_x(b)$ 与 $x$ 无关，求 $B,\Xi$；说明 (38.4) 和 (38.6) 给出怎样的结论。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　两种时间误差界。** 已知 $\epsilon\le1/20$。求 $k=4$ 时完整提升动力学的误差上界及块平均动力学的误差上界，解释两者为何可能不同。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　块平均二步误差。** 不使用 (38.5) 的任意步展开，直接以 $PJ=J\bar P+B$ 证明 (38.7)，并说明何以其算子范数确等于 $\epsilon^2$。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　定量谱下界。** 若粗、细空间的谱隙证书分别为 $a=1/3,b=2/3$，耦合 $\|B\|\le1/6$，利用 (38.10) 求整体谱隙的严格正下界。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　三节点的精确细型。** 对正文第38.4节的例子，直接计算 $h=(1,-1,0)$ 的 $\|h\|_\pi^2$ 与 $\langle h,Ah\rangle_\pi$，从而核对细空间最小特征值为 $5/8$。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
