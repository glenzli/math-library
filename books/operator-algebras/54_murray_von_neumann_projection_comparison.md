# 第五十四章　两个投影怎样在中心分量上比较大小

在矩阵代数里，能否把一个投影的像等距送进另一个投影的像，取决于两个整数秩。一般 von Neumann 代数未必有整数秩，允许使用的等距也必须留在原代数里。本章证明，只要先按中心投影切开，两个投影就能分别在相反方向比较；在因子中没有非平凡中心投影，所以不必先切分就能判定至少一个比较方向成立。

## 54.1　部分等距表示同一个尺寸

设 $M\subseteq\mathcal B(H)$ 是非零 von Neumann 代数，投影及部分等距算子沿用[第五十二章](52_projection_lattices_supports_and_polar_decomposition.md)的定义。

**定义 54.1（等价与次等价）。** 对投影 $p,q\in M$，如果存在 $v\in M$ 使 $v^*v=p$、$vv^*=q$，写 $p\sim q$，称为 Murray–von Neumann 等价；若只要求 $vv^*\le q$，则写 $p\precsim q$，称为次等价。这里不是用 $pH,qH$ 的抽象 Hilbert 维数作定义：实现二者比较的部分等距必须属于 $M$。

$p\sim p$ 可取 $v=p$，对称性由取伴随得到。若 $v$ 实现 $p\precsim q$，$w$ 实现 $q\precsim r$，则 $(wv)^*(wv)=v^*qv=p$，且 $(wv)(wv)^*=w(vv^*)w^*\le w q w^*\le r$，所以次等价传递；若原来两次都是等价，相应末投影也都是等号，得到等价的传递性。另有 $p\le q$ 时 $p\precsim q$，可直接取 $v=p$。

**命题 54.2（范数相近的投影酉等价）。** 若 $p,q$ 是同一个含幺 $C^*$ 代数中的投影且 $\|p-q\|<1$，则存在该代数中的酉元 $u$，使 $upu^*=q$。特别地 $p\sim q$。

**证明。** 令 $x=qp+(1-q)(1-p)$，则 $xp=qx$，且计算得 $x-1=(q-p)(2p-1)$。因为 $2p-1$ 是酉，$\|x-1\|<1$，Neumann 级数使 $x$ 在原代数中可逆。由 $xp=qx$ 及其伴随得 $x^*x$ 与 $p$ 交换，所以由连续函数演算 $(x^*x)^{-1/2}$ 也与 $p$ 交换。令 $u=x(x^*x)^{-1/2}$，则 $u^*u=1$，又因 $u$ 可逆，得 $uu^*=1$。它满足 $up=qu$，所以 $upu^*=q$。取 $up$ 作部分等距，便得到等价。

## 54.2　最大配对以后，只可能剩下不同的中心块

**定理 54.3（中心比较）。** 对任意投影 $p,q\in M$，存在中心投影 $z\in Z(M)$ 使
$$
zp\precsim zq,\qquad (1-z)q\precsim(1-z)p .
\tag{54.1}
$$
当 $M$ 是因子时，对任意 $p,q$ 至少有 $p\precsim q$ 或 $q\precsim p$。

**证明。** 考虑所有族 $\{v_i\}$，其中每个 $v_i$ 是非零部分等距、初始投影 $p_i=v_i^*v_i\le p$ 两两正交、末投影 $q_i=v_iv_i^*\le q$ 也两两正交。用包含关系排序，任何链的并仍满足条件，空族也允许。由 Zorn 引理选一族极大的配对。

对有限子集 $F$ 令 $v_F=\sum_{i\in F}v_i$。两个投影族的正交性分别给交叉项消失，并且
$$
v_F^*v_F=\sum_{i\in F}p_i,\qquad v_Fv_F^*=\sum_{i\in F}q_i.
$$
例如 $v_i^*v_j=v_i^*q_iq_jv_j=0$ 对 $i\ne j$，另一类交叉项用初投影。每个 $v_F$ 是收缩；对固定 $\xi$，$\sum_i\|v_i\xi\|^2=\sum_i\|p_i\xi\|^2\le\|\xi\|^2$（和理解为有限部分和的上确界），而 $v_i\xi$ 位于相互正交的值域中，故有限部分和构成范数 Cauchy 网。对 $v_F^*$ 也成立。于是 $v_F$ 与 $v_F^*$ 同时强收敛，极限互为伴随。由 $M$ 的强闭性，极限 $v$ 在 $M$。在有界的强收敛网上乘积可取强极限：先让右因子逼近固定向量上的像，再用左因子的统一范数界与其强收敛。因此
$$
v^*v=p_0:=\bigvee_i p_i,\qquad
vv^*=q_0:=\bigvee_i q_i
$$
成立，投影部分和的强极限由命题 52.1 确定。

令 $p_1=p-p_0$、$q_1=q-q_0$。若存在非零 $a\in q_1 M p_1$，它的极分解部分等距在 $M$ 内，初投影不超过 $p_1$，末投影不超过 $q_1$，所以可加进已选族中，违反极大性。于是 $q_1 M p_1=0$，由[第五十三章](53_central_support_and_closed_von_neumann_ideals.md)的中心支撑判据，有 $z(p_1)z(q_1)=0$。取 $z=I-z(p_1)$，则 $zp_1=0$ 且 $(I-z)q_1=0$。$zv$ 从 $zp_0=zp$ 等距送进 $zq_0\le zq$；$(I-z)v^*$ 从 $(I-z)q_0=(I-z)q$ 等距送进 $(I-z)p_0\le(I-z)p$。这正是 (54.1)。在因子中，$z$ 只能等于 $0$ 或 $I$，得到最后断言。若 $p$ 或 $q$ 为零，极大族可以是空族，以上推导仍成立。

## 54.3　有忠实迹的因子恢复数值比较

**推论 54.4（由迹读出尺寸）。** 设 $M$ 是带忠实迹态 $\tau$ 的因子。对投影 $p,q$，
$$
p\precsim q\Longleftrightarrow \tau(p)\le\tau(q),\qquad
p\sim q\Longleftrightarrow \tau(p)=\tau(q).
$$
本结论不用假定迹在递增极限下连续。

**证明。** 若 $p\precsim q$，取 $v^*v=p$、$vv^*\le q$。迹性质和正性给 $\tau(p)=\tau(vv^*)\le\tau(q)$；若 $vv^*=q$ 就是等号。反过来，若 $\tau(p)\le\tau(q)$，定理 54.3 给出两个比较方向之一。若已 $p\precsim q$，第一结论成立；否则取 $v^*v=q$、$vv^*\le p$，则 $\tau(q)\le\tau(p)$，两者相等。由忠实性及 $\tau(p-vv^*)=0$ 得 $p=vv^*$，故 $p\sim q$。为证明第二结论的反向，在 $\tau(p)=\tau(q)$ 时，上述比较保证 $p\precsim q$，其实现者的末投影与 $q$ 的差为迹零正元，仍由忠实性推出相等。

## 习题

[查看本章题解](SOLUTIONS.md#第五十四章)

<div data-mb-exercise="ch54-ex01">

**练习 54.1（矩阵中恢复通常秩比较）。** 对 $p,q\in M_n(\mathbb C)$ 的投影，证明 $p\precsim q$ 当且仅当 $\operatorname{rank}p\le\operatorname{rank}q$，并直接从两组正交基写出一份实现者。

</div>

<div data-mb-exercise="ch54-ex02">

**练习 54.2（逼近单位球的边界为什么不能取等）。** 在 $M_2(\mathbb C)$，举出 $\|p-q\|=1$ 而 $p,q$ 不酉等价的两个投影。再举出同样距离为一但酉等价的一对。由此说明命题 54.2 的不等式性质。

</div>

<div data-mb-exercise="ch54-ex03">

**练习 54.3（必须切中心的一个例子）。** 在 $M=M_2(\mathbb C)\oplus M_3(\mathbb C)$ 中，令 $p=I_2\oplus E_{11}$、$q=E_{11}\oplus(E_{11}+E_{22})$。证明两者无论哪个全局次等价方向都不成立；找出使 (54.1) 成立的中心投影，并逐块写出实现。

</div>

<div data-mb-exercise="ch54-ex04">

**练习 54.4（总迹相等不能替代逐块比较）。** 在 $M=M_2(\mathbb C)\oplus M_2(\mathbb C)$ 取 $\tau(a,b)=\frac12(\operatorname{tr}_2(a)+\operatorname{tr}_2(b))$，其中 $\operatorname{tr}_2(I_2)=1$。给一对总迹相等但不等价的投影，并使用中心分量解释推论 54.4 为什么没有被反驳。

</div>

<div data-mb-exercise="ch54-ex05">

**练习 54.5（有公共份额当且仅当有非零交叉角）。** 对投影 $p,q$，证明 $qMp\ne0$ 当且仅当存在两个非零投影 $p'\le p$、$q'\le q$ 满足 $p'\sim q'$。据此，用中心支撑描述不存在任何非零等价子投影的情形。

</div>
