# 第三十四章　有一条不做功的热路时，为什么慢到极限反而最浪费

如果机芯和两个热库之间只有串联接触，开得越慢，换热的温降越小，热效率就越接近 Carnot。现实中还可能有一条不经过机芯的热路，例如两端之间的寄生导热：冷热库温度固定时，哪怕机芯快停了，旁路仍在把热送往冷端。此时开慢了可以减少内部支路的损失，却让旁路热流占据热账的大部分。我们沿用上一章的可解模型，算出最高效率如何从零功率端点移到一个真正做功的内点，并分清这个新点与最大功率点。

## 34.1　发动机不变，热库的账变了

继续用 $T_h,T_c,G,r,\theta$ 和 (33.4)，另设从热库直达冷库的被动热导为 $G_\ell\ge0$。它消耗的热量率为 $J_\ell=G_\ell(T_h-T_c)$，不提供功。只要热库保持等温且旁路不改变 $G_h,G_c$，机芯仍吸 $Q_h$、排 $Q_c$，输出 $P$ 仍为原来的 $Q_h-Q_c$。但热库测到的是 $Q_h+J_\ell$ 和 $Q_c+J_\ell$，所以整机效率为
$$
 \ell=\frac{J_\ell}{GT_h},\qquad
 \eta_\ell(r)=\frac{P}{Q_h+J_\ell}
   =\frac{(1-r)(r-\theta)}{(1+\ell)r-\theta},
 \qquad \theta<r<1.
 \tag{34.1}
$$
旁路额外的熵产 $J_\ell(1/T_c-1/T_h)$ 始终非负，且与机芯的工作点无关。只要 $\ell>0$，$r\downarrow\theta$ 时机芯吸热和输出都趋零，分母却有恒定漏热，因此 $\eta_\ell\to0$。当 $r\uparrow1$ 时也因输出为零而 $\eta_\ell\to0$。漏热若为零，(34.1) 在开区间退为 $1-r$，左端给出的则是 Carnot 的零功率极限。

## 34.2　把最高效率化成两个互反项的平衡

令
$$
 D=(1+\ell)r-\theta,\qquad A=1+\ell-\theta,\qquad B=\ell\theta .
$$
当 $\ell>0$ 时，$A>B>0$，并且 $r\in(\theta,1)$ 变为 $D\in(B,A)$。于是
$$
 \eta_\ell(r)
 =\frac{(A-D)(D-B)}{(1+\ell)^2D}
 =\frac{A+B-D-AB/D}{(1+\ell)^2}.
 \tag{34.2}
$$
化去分式之后，困难只在于最小化 $D+AB/D$。

**定理 34.1（固定旁路漏热时的两个最优点）。** 若 $\ell>0$，最高效率唯一在
$$
 r_\eta=\frac{\theta+\sqrt{\ell\theta(1+\ell-\theta)}}{1+\ell},
 \qquad
 \eta_\ell^{\max}=
 \frac{\bigl(\sqrt{1+\ell-\theta}-\sqrt{\ell\theta}\bigr)^2}{(1+\ell)^2}
 \tag{34.3}
$$
达到；最大功率仍唯一在 $r_P=\sqrt{\theta}$ 达到。两者满足 $\theta<r_\eta<r_P<1$，因此效率最优点有正功率，但功率严格小于 $P_{\max}$。

**证明。** 在 (34.2) 中，$D+AB/D\ge2\sqrt{AB}$，且唯一等号为 $D=\sqrt{AB}\in(B,A)$，代回即得 (34.3)。漏热不改变 $P$，故最大功率点不动。在 $r_P$ 处 $P'(r_P)=0$，而 $Q_h'(r_P)=G T_h\theta/r_P^2>0$，因此
$$
 \eta_\ell'(r_P)
  =-\frac{P(r_P)Q_h'(r_P)}{[Q_h(r_P)+J_\ell]^2}<0 .
$$
从 (34.2) 求导可见效率在 $r_\eta$ 之前严格上升、之后严格下降，故 $r_P>r_\eta$。$\square$

固定温差的模型中，更大的寄生热导不是通过改变机芯的最优功率来惩罚效率，而是改写了功率的热成本。有限热传导和漏热的其他可解模型可参见[关于内可逆热机漏热的研究](https://www.aub.edu.lb/msfea/research/Documents/CFD-P75.pdf)；本章结论只对应 (34.1) 的恒温旁路，无需把其他模型的优化结果混进来。

## 34.3　小漏热并不只给一个线性小改动

固定 $0<\theta<1$，从 (34.3) 展开并记 $\eta_C=1-\theta$：
$$
 \begin{aligned}
 r_\eta-\theta
    &=\sqrt{\theta\eta_C\ell}+O(\ell),\\
 \eta_\ell^{\max}
    &=\eta_C-2\sqrt{\theta\eta_C\ell}+O(\ell)
       \qquad(\ell\downarrow0).
 \end{aligned}
 \tag{34.4}
$$
这一平方根来自最佳工作点也会挪动。若固定 $r$，漏热的修正只是一阶；若想在漏热下尽可能靠近原先的 Carnot 边界，就得同时安排 $r-\theta$ 不太大以降低接触损失、也不太小以免热漏独占输入。两个损失在最优时同阶。

相反，$\ell\to\infty$ 时，(34.3) 给 $r_\eta\to\sqrt\theta$，而 $\ell\eta_\ell^{\max}\to(1-\sqrt\theta)^2$。当输入主要被巨大且固定的旁路热流占据时，省热开法的相对分母已没多少可调，所以效率最优点靠近功率最优点，但整体效率趋零。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　两个最优点相差多少。** 取 $\theta=1/4$、$\ell=1/4$，求最高效率点的 $r_\eta,\eta_\ell^{\max}$ 和该处的无量纲功率，并同最大功率点的效率比较。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　按总热账核对 Carnot 界。** 写出两只热库的总熵变率 $\dot S_{\mathrm{tot}}$，验证
$T_c\dot S_{\mathrm{tot}}=(1-\theta)(Q_h+J_\ell)-P$。解释为什么旁路没有做功，却一定使这个工作点的整机效率下降。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　很小的一条漏热支路。** 从 (34.3) 证明 (34.4)，并用 (33.4) 算出 $p(r_\eta)$ 在 $\ell\downarrow0$ 时的首项。此时效率趋向 Carnot 是否也保有非零功率极限？

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　漏热占绝大多数时，为什么两个最优点合拢。** 令 $\ell\to\infty$，用 (34.3) 求 $r_\eta$ 的极限和 $\ell\eta_\ell^{\max}$ 的极限；再直接从 (34.1) 说明这个结论的原因。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　不降最大功率，能容忍多少漏热。** 固定 $\theta$，希望仍在最大功率点运行，同时保证整机效率至少为 $\eta_{\min}>0$。写出对 $\ell$ 的充要条件，说明何时即使完全封住旁路也做不到。

</div>

[查看习题解答](SOLUTIONS.md#第三十四章)
