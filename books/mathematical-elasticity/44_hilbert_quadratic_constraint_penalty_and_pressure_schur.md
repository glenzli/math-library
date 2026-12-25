# 第四十四章　从体积惩罚走向精确约束时，怎样在一般 Hilbert 空间内理解压力与能量误差

上一章在常系数环面上通过横向和纵向 Fourier 投影，算出了不可压缩极限的位移、压力及精确能量差。更一般的系数下，各 Fourier 模态可能混合，但这个问题仍有一个清楚的抽象结构：严格正定的二次能量加一个线性约束。在 Hilbert 空间内，通过消去位移、保留乘子，可以形成一个正定的 Schur 补。本章证明这个结构的量化界，并得到体积惩罚误差的精确算子公式和能量渐近式。以下是一般二次变分理论，并非对某个具体弹性器件的设计。

## 44.1　约束、惩罚和正定的基本算子

设 $U,Q$ 是实 Hilbert 空间，范数分别为 $\|\cdot\|_U,\|\cdot\|_Q$。令 $A:U\to U$ 为有界自伴算子，满足严格正定条件
$$
 \mu_-\|v\|_U^2\le a(v,v):=\langle Av,v\rangle_U
                    \le\mu_+\|v\|_U^2,\qquad
 0<\mu_-\le\mu_+<\infty .
 \tag{44.1}
$$
这里 $A$ 由二次型经 Riesz 表示得到；对一般连续线性力泛函也用其 Riesz 向量 $f\in U$ 表示。由有界强制型的 Lax–Milgram 定理，$A$ 有有界逆且 $\|A^{-1}\|\le1/\mu_-$。

令 $B:U\to Q$ 是有界线性算子，假定存在连续线性右逆 $R:Q\to U$，满足
$$
 BR=I_Q,\qquad \|R\|_{\rm op}\le C_R<\infty.
 \tag{44.2}
$$
这排除了约束空间中无法由 $U$ 的变量产生的分量。精确约束最小化的是
$$
 J_\infty(v)=\tfrac12a(v,v)-\langle f,v\rangle_U
             \quad(v\in\ker B);
$$
有限惩罚则最小化全空间上的
$$
 J_\lambda(v)=\tfrac12a(v,v)+\frac{\lambda}{2}\|Bv\|_Q^2
                      -\langle f,v\rangle_U,\qquad\lambda>0 .
 \tag{44.3}
$$
在精确约束的方程中，沿用上一章压力符号 $Au_\infty-B^*p_\infty=f$。因此有限惩罚乘子定义为 $p_\lambda=-\lambda Bu_\lambda$，恰好使有限问题写成 $Au_\lambda-B^*p_\lambda=f$。这一符号应与 $B=\operatorname{div}$ 时的压力梯度方程一致。

## 44.2　消去位移得到 Schur 补

定义在 $Q$ 上的算子和右端
$$
 S=BA^{-1}B^*,\qquad g=BA^{-1}f .
 \tag{44.4}
$$
$S$ 有界自伴，非负性来自 $\langle Sq,q\rangle_Q=\langle A^{-1}B^*q,B^*q\rangle_U\ge0$。然而为了得到唯一压力，需要它严格正定。

**引理 44.1（Schur 补的严格界）。**
$$
 \langle Sq,q\rangle_Q
    =\sup_{v\in U,\ v\ne0}
          \frac{|\langle q,Bv\rangle_Q|^2}{a(v,v)},\qquad
 s_-\|q\|_Q^2\le\langle Sq,q\rangle_Q\le s_+\|q\|_Q^2,
 \tag{44.5}
$$
其中 $s_-=(\mu_+ C_R^2)^{-1}>0$，$s_+=\|B\|_{\rm op}^2/\mu_-$。

**证明。** 在 $a$ 所定义的等价 Hilbert 内积下，
$\langle q,Bv\rangle_Q=a(A^{-1}B^*q,v)$。Cauchy 不等式给商不超过 $a(A^{-1}B^*q,A^{-1}B^*q)=\langle Sq,q\rangle_Q$，若 $A^{-1}B^*q\ne0$，取该向量为 $v$ 恰达等号；若为零，则全部分子均零。上界由 (44.1) 和 $B$ 的有界性得出。非零 $q$ 时取 $v=Rq$（因 $BRq=q$ 它必非零），分子为 $\|q\|_Q^4$，分母不超过 $\mu_+ C_R^2\|q\|_Q^2$，给下界。$q=0$ 的两个界显然。证毕。

这给 $S$ 在 $Q$ 上的有界逆，由 Lax–Milgram 或有界自伴算子的正谱下界均可推出。

**定理 44.2（精确约束和有限惩罚的乘子解）。** 二次最小问题各有唯一解；精确约束乘子唯一，且
$$
 \begin{aligned}
 p_\infty&=-S^{-1}g,&
 u_\infty&=A^{-1}(f+B^*p_\infty),\\
 p_\lambda&=-(S+\lambda^{-1}I_Q)^{-1}g,&
 u_\lambda&=A^{-1}(f+B^*p_\lambda).
 \end{aligned}
 \tag{44.6}
$$

**证明。** 对精确约束，按第一行定义后，位移满足 $Au_\infty-B^*p_\infty=f$，且 $Bu_\infty=g+Sp_\infty=0$。对任意 $v\in\ker B$，$\langle p_\infty,Bv\rangle=0$，于是得到该约束空间的第一变分条件。由于 $A$ 严格正定，平方完成给唯一最小点。若另一乘子满足同一方程，则其差被 $B^*$ 消去，从而被 $S$ 消去；$S$ 可逆，差为零。

在惩罚问题中，第一变分给 $Au_\lambda+\lambda B^*Bu_\lambda=f$，令 $p_\lambda=-\lambda Bu_\lambda$ 后可解位移为 $A^{-1}(f+B^*p_\lambda)$。代进压力定义给
$(S+\lambda^{-1}I_Q)p_\lambda=-g$。该算子严格正定可逆，得到第二行，回代即为惩罚问题的唯一临界点；能量的严格凸性使之也是唯一最小点。证毕。

## 44.3　惩罚误差的精确形式与统一率

**定理 44.3（压力和位移的一阶惩罚误差）。** 对 $\lambda>0$，
$$
 \begin{aligned}
 p_\lambda-p_\infty
     &=-\lambda^{-1}(S+\lambda^{-1}I_Q)^{-1}p_\infty,\\
 Bu_\lambda&=-\lambda^{-1}p_\lambda,\qquad
 u_\lambda-u_\infty=A^{-1}B^*(p_\lambda-p_\infty).
 \end{aligned}
 \tag{44.7}
$$
因此
$$
 \|p_\lambda-p_\infty\|_Q
    \le\frac{\|p_\infty\|_Q}{1+\lambda s_-},\qquad
 \|Bu_\lambda\|_Q\le\lambda^{-1}\|p_\infty\|_Q,\qquad
 \|u_\lambda-u_\infty\|_U
   \le\frac{\|B\|_{\rm op}}{\mu_-}
          \frac{\|p_\infty\|_Q}{1+\lambda s_-}.
 \tag{44.8}
$$
当 $\lambda\to\infty$，
$$
 \lambda(p_\lambda-p_\infty)\to -S^{-1}p_\infty,\qquad
 \lambda Bu_\lambda\to-p_\infty.
 \tag{44.9}
$$

**证明。** 从 (44.6)，$(S+\lambda^{-1}I)p_\lambda=Sp_\infty$，相减即第一式；另两式由压力定义和位移公式直接得出。利用引理44.1，$(S+\lambda^{-1}I)^{-1}$ 范数至多 $(s_-+\lambda^{-1})^{-1}$，得第一压力界。又 $p_\lambda=(S+\lambda^{-1}I)^{-1}Sp_\infty$；由 $S$ 的自伴正谱性质，该算子的谱乘子是 $s/(s+\lambda^{-1})\in[0,1]$，所以 $\|p_\lambda\|\le\|p_\infty\|$，并由此得到散度（约束残差）界。最后用 $\|A^{-1}\|\le1/\mu_-$ 与 $\|B^*\|=\|B\|$ 得位移界。

由预解式恒等式，
$$
 \|(S+\lambda^{-1}I)^{-1}-S^{-1}\|
 \le\frac{\lambda^{-1}}{s_-(s_-+\lambda^{-1})}\to0.
$$
故 (44.7) 第一式乘 $\lambda$ 后取极限得到 (44.9) 第一式；压力本身强收敛，约束残差的缩放极限立即得到。证毕。

若 $p_\infty\ne0$，(44.9) 第一极限非零（$S$ 可逆），后一极限也非零；位移差乘 $\lambda$ 后趋到 $-A^{-1}B^*S^{-1}p_\infty$，该向量也非零，因为 $B^*$ 单射（$B^*q=0$ 则 $Sq=0$）。所以一阶误差不仅是普遍上界，在非平凡乘子时还是精确的强范数阶。

## 44.4　最小能量差及其下一阶

令 $m_\lambda=J_\lambda(u_\lambda)$、$m_\infty=J_\infty(u_\infty)$。

**命题 44.4（惩罚能量差的谱公式）。** 有
$$
 m_\infty-m_\lambda
    =\frac{1}{2\lambda}\langle S(S+\lambda^{-1}I)^{-1}p_\infty,
                              p_\infty\rangle_Q\ \ge0.
 \tag{44.10}
$$
当 $\lambda\to\infty$，更精确地，
$$
 m_\infty-m_\lambda
 =\frac{\|p_\infty\|_Q^2}{2\lambda}
      -\frac{\langle S^{-1}p_\infty,p_\infty\rangle_Q}{2\lambda^2}
      +O(\lambda^{-3}).
 \tag{44.11}
$$

**证明。** 在各自的平衡方程取位移自身作测试，且利用 $Bu_\infty=0$，给 $m_\lambda=-\langle f,u_\lambda\rangle_U/2$、$m_\infty=-\langle f,u_\infty\rangle_U/2$。由 (44.7)，两者差为
$$
 \frac12\langle BA^{-1}f,p_\lambda-p_\infty\rangle_Q
 =-\frac12\langle Sp_\infty,p_\lambda-p_\infty\rangle_Q.
$$
代乘子差即得 (44.10)，非负性由谱乘子 $s/(s+\lambda^{-1})>0$ 得知。对大 $\lambda$，在算子范数中用有界的 $S^{-1}$ 展开
$$
 S(S+\lambda^{-1}I)^{-1}
      =(I+\lambda^{-1}S^{-1})^{-1}
      =I-\lambda^{-1}S^{-1}+O(\lambda^{-2}).
$$
代入 (44.10) 即得 (44.11)。证毕。

例如若 $S=sI_Q$（$s>0$），则能量差恰为
$\|p_\infty\|^2/(2(\lambda+s^{-1}))$，压力也满足 $p_\lambda=\lambda s/(1+\lambda s)\,p_\infty$。第四十三章常系数周期弹性对应 $s=(2\mu)^{-1}$，因此这些公式恢复原本的显式结果。变系数情况下 $S$ 不一定是一个标量乘子，但只要右逆与强制性依旧成立，同样的一阶误差与能量展开仍适用。

## 习题

<div data-mb-exercise="ch44-ex01">

**练习 44.1。** 令 $U=\mathbb R^2,Q=\mathbb R$，$A=\operatorname{diag}(2,3)$、$B(v_1,v_2)=v_1$、$f=(1,2)$。求 $S,g$ 与约束解、压力，再求惩罚解及压力。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2。** 在引理44.1 中，利用 $a$ 内积的 Cauchy 不等式求出商的上确界；若 $R$ 是范数不超过一的右逆，说明 $s_-$ 可以取多少。

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3。** 当 $s_-\ge1/4$ 且 $\|p_\infty\|_Q=2$ 时，求 $\lambda=10$ 的压力误差与约束残差上界；若压力不为零，说明该阶随 $\lambda$ 增大是否可能普遍改善为 $o(\lambda^{-1})$。

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4。** 若 $S=2I_Q$，从 (44.10) 求精确能量差，并核对 (44.11) 的前两项系数。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5。** 设 $g=BA^{-1}f=0$。证明约束解、所有有限惩罚解与无约束解都重合，压力也为零；解释为何在该例子中惩罚误差阶的主系数必须取零。

</div>
