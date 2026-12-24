# 第二十八章　平均预解算子，而不是直接平均原来的单调图

前面利用极大单调关系的预解算子构造了多种分裂迭代，也讨论了不一致约束和平均漂移。对于多个单调关系，还可以先将它们各自变为处处定义的单值预解映射，再对这些映射作加权平均。这种操作与直接相加原来的多值图不同：即使各图的定义域没有交集，平均后的预解仍然可以有效定义新的极大单调关系。本章建立这类预解平均的图构造、逆运算对偶、公共零点判据和强单调常数的调和尺度，说明平均发生在什么层面会实际改变算子。

## 28.1 从牢固非扩张映射恢复单调图

令 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 为极大单调关系，$\gamma>0$。记其预解为
$$
 J_{\gamma A}=(I+\gamma A)^{-1}.
$$
由先前的 Minty 理论，它处处有定义、单值，并满足牢固非扩张不等式
$$
 \|J_{\gamma A}x-J_{\gamma A}y\|^2
 \le\langle J_{\gamma A}x-J_{\gamma A}y,x-y\rangle.
$$
反过来，这个不等式本身就足以从一个单值映射恢复极大单调关系。

**引理 28.1（牢固非扩张映射的逆图构造）。** 若 $J:H\to H$ 处处定义且牢固非扩张，定义多值图
$$
 \operatorname{gra}R=\left\{(Jx,(x-Jx)/\gamma):x\in H\right\}.
$$
则 $R$ 是极大单调关系，且 $J=J_{\gamma R}$。

**证明。** 对两个图点 $(p,u),(q,v)$，取 $p=Jx,q=Jy$，则
$$
 \langle p-q,u-v\rangle
 =\frac1\gamma[\langle Jx-Jy,x-y\rangle-\|Jx-Jy\|^2]\ge0.
$$
所以图单调。若某个 $(p,u)$ 与整个图单调相关（可将它加入图而保持单调），取 $x=p+\gamma u$，并令 $q=Jx,v=(x-q)/\gamma$，则 $(q,v)$ 属于图，且
$$
 \langle p-q,u-v\rangle=-\frac1\gamma\|p-q\|^2\ge0,
$$
故 $p=q,u=v$，该点已经在图中，证明极大性。最后对每个 $x$，图构造给 $x=Jx+\gamma u$ 且 $u\in R(Jx)$，即 $Jx=J_{\gamma R}x$。单调性也保证预解单值。证毕。

## 28.2 加权预解平均与逆对偶

设 $A_1,\ldots,A_m$ 为极大单调关系，权重 $\lambda_i>0$、$\sum_i\lambda_i=1$。定义
$$
 J=\sum_{i=1}^m\lambda_iJ_{\gamma A_i},\qquad
 R_\gamma(A_1,\ldots,A_m)=\gamma^{-1}(J^{-1}-I).
 \tag{28.1}
$$
右侧是关系意义的逆，不假定 $J$ 为一对一映射。称这个关系为预解平均；权重在记号中省略。

**定理 28.2（预解平均的存在及反演）。** $R_\gamma$ 为极大单调关系，其预解恰为上述加权平均；并且
$$
 R_\gamma(A_1,\ldots,A_m)^{-1}
 =R_{1/\gamma}(A_1^{-1},\ldots,A_m^{-1}). \tag{28.2}
$$

**证明。** 记 $d_i=J_{\gamma A_i}x-J_{\gamma A_i}y$。平方范数凸性与各自牢固非扩张性给
$$
 \left\|\sum_i\lambda_i d_i\right\|^2
 \le\sum_i\lambda_i\|d_i\|^2
 \le\left\langle\sum_i\lambda_i d_i,x-y\right\rangle.
$$
所以 $J$ 满足引理 28.1，从而得到 (28.1) 的极大单调性及预解恒等式。对任意极大单调关系 $A$，若 $p=J_{\gamma A}x$，则 $x-p\in\gamma A p$，即 $p\in \gamma^{-1}A^{-1}(x-p)$，故
$$
 J_{(1/\gamma) A^{-1}}x=x-J_{\gamma A}x.
$$
将此式对各 $A_i$ 加权平均，利用权重和为一，得到
$$
 \sum_i\lambda_iJ_{(1/\gamma)A_i^{-1}}
 =I-\sum_i\lambda_iJ_{\gamma A_i}
 =J_{(1/\gamma)R_\gamma^{-1}}.
$$
同一个步尺度下的预解唯一决定关系图（引理 28.1 的构造），所以得 (28.2)。证毕。

对标量线性算子 $A_i x=a_i x$，$a_i\ge0$，预解是乘数 $1/(1+\gamma a_i)$。因此预解平均仍为标量乘数算子，其系数是
$$
 a_{\mathrm{eff}}=
 \frac1\gamma\left[\left(\sum_i\frac{\lambda_i}{1+\gamma a_i}\right)^{-1}-1\right].
 \tag{28.3}
$$
当 $\gamma\downarrow0$，展开倒数得 $a_{\mathrm{eff}}\to\sum_i\lambda_i a_i$；若所有 $a_i>0$，则 $\gamma\to\infty$ 时趋于调和平均 $(\sum_i\lambda_i/a_i)^{-1}$。这直接表示了预解尺度如何在两种平均机制之间变化。

## 28.3 公共零点与不一致约束

对关系 $R$，定义 $\operatorname{zer}R=\{z:0\in Rz\}$，它恰是任意正尺度预解的固定点集。

**定理 28.3（公共零点存在时不产生额外零点）。** 若 $\bigcap_i\operatorname{zer}A_i\ne\varnothing$，则
$$
 \operatorname{zer}R_\gamma=\bigcap_i\operatorname{zer}A_i.
$$

**证明。** 公共零点是所有预解的固定点，所以也固定其平均。反过来设 $z$ 是平均预解的固定点，并选择一个公共零点 $p$。牢固非扩张映射 $J_i=J_{\gamma A_i}$ 及 $J_ip=p$ 给
$$
 \|J_i z-p\|^2+\|z-J_i z\|^2\le\|z-p\|^2.
$$
可由展开右侧平方以及 $\langle J_iz-p,z-J_iz\rangle\ge0$ 得到。对 $i$ 加权，第一项由平方范数凸性至少为 $\|\sum_i\lambda_iJ_i z-p\|^2=\|z-p\|^2$。因此
$$
 \sum_i\lambda_i\|z-J_i z\|^2\le0.
$$
所有权重严格正，迫使每项为零，故 $z=J_i z$ 对所有 $i$ 成立。证毕。

若公共零点不存在，则结论不能改成无条件的等价。例如在直线上取两个不同单点 $\{a\},\{b\}$ 的法锥关系：$N_{\{a\}}(a)=H$（其他点空值），$N_{\{b\}}$ 类似。其预解恒为投影到单点的常数映射，故加权平均预解恒为 $\lambda a+(1-\lambda)b$。相应关系的零点是此加权中点，但它并不是两个原关系的任何公共零点。平均操作可以给出折中解，并不意味原约束已经相容。

## 28.4 强单调指标的精确调和界

记关系 $A_i$ 是 $\mu_i$-强单调的，$\mu_i\ge0$，即任意图点满足
$$
 \langle p-q,u-v\rangle\ge\mu_i\|p-q\|^2 .
$$

**定理 28.4（预解平均保留强单调）。** 定义
$$
 \theta=\sum_i\frac{\lambda_i}{1+\gamma\mu_i},\qquad
 \mu_{\mathrm{eff}}=\frac{\theta^{-1}-1}{\gamma}.
$$
则 $R_\gamma$ 至少为 $\mu_{\mathrm{eff}}$-强单调。此界由相应标量乘数算子恰好达到。

**证明。** 记 $d_i=J_{\gamma A_i}x-J_{\gamma A_i}y$。各预解图满足 $x-J_{\gamma A_i}x\in\gamma A_i(J_{\gamma A_i}x)$，代入强单调性得
$$
 \langle d_i,x-y\rangle\ge(1+\gamma\mu_i)\|d_i\|^2.
$$
令 $d=\sum_i\lambda_i d_i$。加权向量 Cauchy–Schwarz 不等式给
$$
 \begin{aligned}
 \|d\|^2
 &\le\left(\sum_i\frac{\lambda_i}{1+\gamma\mu_i}\right)
 \left(\sum_i\lambda_i(1+\gamma\mu_i)\|d_i\|^2\right)\\
 &\le\theta\langle d,x-y\rangle .
 \end{aligned}
$$
第一步可以先对任意单位向量与 $d$ 的内积使用标量 Cauchy–Schwarz，再取上确界。由引理 28.1，对应的图点差为 $(d,(x-y-d)/\gamma)$，其单调内积至少为
$$
 \frac1\gamma(\theta^{-1}\|d\|^2-\|d\|^2)
 =\mu_{\mathrm{eff}}\|d\|^2.
$$
这证明强单调常数下界。若 $A_i=\mu_i I$，公式 (28.3) 恰给同一系数，所以在只知道原常数的情况下，这个统一下界不能再提高。证毕。

若至少一个 $\mu_i>0$ 且其权重大于零，则 $\theta<1$，所以平均关系具有严格正的强单调常数。这个结论并不要求每一个输入关系都强单调。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1** 在直线上取 $A_1=I,A_2=3I$、等权且 $\gamma=1$。求预解平均映射及关系本身，比较它和直接算子平均。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2** 在直线上取两个单点 $\{0\}$ 与 $\{4\}$ 的法锥关系，权重分别为 $1/4,3/4$。求预解平均的零点、定义域及这个点上的关系值。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3** 设 $A_1,A_2$ 的强单调常数分别为零与三，等权且 $\gamma=1$。计算仅根据这些常数可保证的预解平均强单调下界。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4** 在第一题的标量例子中，直接求两个逆关系的预解平均（用 $1/\gamma=1$），再与原平均关系的逆比较。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5** 若 $A_i=N_{C_i}$ 为非空闭凸集的法锥关系且 $\cap_i C_i\ne\varnothing$，证明平均投影 $J=\sum_i\lambda_i P_{C_i}$ 的全部固定点恰是交集，并解释为何定义这样的映射不需要找到一个连续可微的目标函数。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
