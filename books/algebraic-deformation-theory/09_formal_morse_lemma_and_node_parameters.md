# 第九章　形式 Morse 引理与普通二重点的参数

考虑 $xy+t(x+y)=0$。一阶看起来什么也没发生：两项都被第八章的偏导理想消去了。但把交叉点挪回原点后，方程变成 $xy-t^2=0$。只要 $t^2$ 仍存在，这就不是原来的交叉轴。本章找出这个常数，并精确区分「同一个函数换了坐标」与「给出同一个带标记超曲面」。

## 9.1　在域上把非退化二次项留下

设 $\operatorname{char}k\ne2$，记 $\mathbf x=(x_1,\ldots,x_n)^{\mathsf T}$，$q(\mathbf x)=\mathbf x^{\mathsf T}Q\mathbf x$，其中 $Q$ 是可逆的对称 $k$-矩阵。若原形式方程 $f$ 没有常项和一次项，二次齐次项为 $q$，则称它在原点有非退化二次部；当它定义的是超曲面奇点时，称此类为普通二重点。这里研究的是形式局部环，不涉及解析级数的收敛范围。

**命题 9.1（域上的形式二次标准形）。** 上述 $f$ 可以由线性部为恒等的 $k$-幂级数代换化为 $q$。

**证明。** 假设已消掉第 $3$ 至第 $d-1$ 次项，余下的第 $d$ 次齐次项为 $h_d$，其中 $d\ge3$。把每个单项式分给一个整除它的变量，可写 $h_d=\mathbf x^{\mathsf T}\mathbf r$，各 $r_i$ 齐次次数 $d-1$。代入
$$
\mathbf x\longmapsto\mathbf x-\tfrac12 Q^{-1}\mathbf r
$$
后，$q$ 的交叉项为 $-h_d$，额外的平方项次数 $2d-2>d$；把该代换代入 $h_d$ 或更高项也不改动它们到 $d$ 次为止的系数。故恰好消去本阶，并且不改动低阶。

这些代换的修正次数趋于无穷，故每个总次数截断只需有限次复合，得到一个形式代换。各截断的线性部都是恒等：在模 $(\mathbf x)^a$ 的截断环中，代换和恒等的差把正次数层提高至少一阶，故用有限的逆级数可逆；逆也相容。因此极限为代数自同构，且逐次消去后 $f$ 的像为 $q$。$\square$

## 9.2　在 Artin 底环上，剩下的是临界值

以下 $R,\mathfrak m$ 与第八章相同，$\mathfrak m^N=0$；$P=R[[x_1,\ldots,x_n]]$。称连续 $R$-代换为带标记代换，若它还原后是环境 $k[[x_1,\ldots,x_n]]$ 上的恒等。变量像允许有属于 $\mathfrak m$ 的常项。形式级数在 $\mathbf p\in\mathfrak m^n$ 可直接代值，因为次数 $\ge N$ 的单项式在那里为零。

**定理 9.2（Artin 底环上的形式 Morse 引理）。** 设 $F\in P$ 还原为 $q$。存在带标记代换 $\Psi$ 使 $\Psi(F)=q+c$，其中 $c\in\mathfrak m$。而且存在唯一 $\mathbf p\in\mathfrak m^n$ 使 $\nabla F(\mathbf p)=0$，这个 $c$ 恰为 $F(\mathbf p)$。因此它不依赖于标准化选了哪些代换。若 $F$ 还原为命题 9.1 中的 $f$，可先把域上代换扩系数到 $R$，并在新坐标中应用此结论。

**证明。** 连续代换 $\mathbf x\mapsto\mathbf x+\mathbf v$ 且 $\mathbf v\in\mathfrak mP^n$ 的变量像在 $(\mathfrak m,\mathbf x)$ 中；代换与恒等之差把 $\mathfrak m^jP$ 送入 $\mathfrak m^{j+1}P$，所以差的 $N$ 次方为零。有限求逆说明它是连续线性双射，故也是代数自同构。

从 $F_1=F$ 开始，设在第 $j$ 步已有 $F_j=q+c_j+E_j$，其中 $c_j=F_j(0)$，$E_j$ 没有常项且各系数在 $\mathfrak m^j$ 中。把 $E_j$ 的各单项式分给一个出现的变量，写成 $\mathbf x^{\mathsf T}\mathbf r_j$，其中 $\mathbf r_j\in\mathfrak m^jP^n$。用 $\mathbf v_j=-\tfrac12Q^{-1}\mathbf r_j$ 作代换：
$$
q(\mathbf x+\mathbf v_j)
=q(\mathbf x)-E_j(\mathbf x)+q(\mathbf v_j).
$$
$q(\mathbf v_j)$ 和 $E_j(\mathbf x+\mathbf v_j)-E_j(\mathbf x)$ 均在 $\mathfrak m^{2j}P$ 中。第二个结论是因为原系数已在 $\mathfrak m^j$，变化后每一项又含至少一个 $\mathbf v_j$ 的分量。常数 $c_j$ 在代换下不变；取出新级数的常项作为 $c_{j+1}$，其余误差就在 $\mathfrak m^{j+1}P$ 中。做至第 $N$ 层，误差为零，所以复合得到 $\Psi(F)=q+c$。若 $N=1$，不做代换即可。

设 $\Psi$ 的变量像为 $\boldsymbol\psi$，取 $\mathbf p=\boldsymbol\psi(0)$。在 $\mathbf x=0$ 对恒等式 $F(\boldsymbol\psi(\mathbf x))=q(\mathbf x)+c$ 求导。雅可比矩阵 $J_{\boldsymbol\psi}(0)$ 还原为单位矩阵，在 $R$ 上可逆，所以链式法则给出 $\nabla F(\mathbf p)=0$；代值给出 $c=F(\mathbf p)$。这给出了存在性。若另一驻点 $\mathbf p'$ 与 $\mathbf p$ 模 $\mathfrak m^j$ 相同，其中 $j\ge1$，则
$$
\nabla F(\mathbf p)-\nabla F(\mathbf p')
\equiv 2Q(\mathbf p-\mathbf p')\pmod{\mathfrak m^{j+1}}.
$$
因为 $\nabla(F-q)$ 的系数全在 $\mathfrak m$ 中，逐单项式比较两个值至少另含一个 $\mathbf p-\mathbf p'$ 的分量。左边为零，$2Q$ 可逆，所以两驻点模 $\mathfrak m^{j+1}$ 相同。从 $j=1$ 迭代至 $N$ 得到相等。$\square$

**例 9.3（同一个一阶方向，不同的较高阶结果）。** 在 $R=k[t]/(t^3)$ 上取 $F=xy+t(x+y)$，有
$$
F=(x+t)(y+t)-t^2.
$$
临界点是 $(-t,-t)$，临界值是 $-t^2$。模 $t^2$ 后它变为零；但在整个 $R$ 上不能被坐标代换消去。下面还要证，即使允许给方程乘单位，也不能把非零参数变为零。

## 9.3　以超曲面为对象时，还要除掉哪些单位

记 $A_c=P/(q+c)$，标记为 $A_c/\mathfrak m A_c\cong k[[\mathbf x]]/(q)$。第八章引理说明每个 $A_c$ 在 $R$ 上平坦。

**定理 9.4（带标记超曲面的参数等价）。** 对 $c,c'\in\mathfrak m$，存在带标记的连续 $R$-代数同构 $A_c\cong A_{c'}$ 当且仅当
$$
c= u c'\qquad\text{对某个 }u\in1+\mathfrak m.
$$
所以平凡形变的判据为 $c=0$。仅比较主理想 $(c),(c')$ 不够，因为带标记同构要求缩放还原为 $1$。

**证明。** 先设有同构。与定理 8.3 相同，把各变量像提升到环境环，减去目标关系 $q+c'$ 的适当倍数，保证环境中的代换 $\boldsymbol\psi$ 模 $\mathfrak m$ 就是恒等。源关系在目标商中消失，因此存在 $U\in P$ 使
$$
q(\boldsymbol\psi(\mathbf x))+c=U(\mathbf x)(q(\mathbf x)+c').
$$
还原后用 $q\ne0$ 和 $k[[\mathbf x]]$ 是整环，得到 $\bar U=1$（所以 $U$ 是单位）。令 $\mathbf p=\boldsymbol\psi(0)$，$J=J_{\boldsymbol\psi}(0)$。在零处求导，利用 $\nabla q(0)=0$，得到
$$
J^{\mathsf T}(2Q)\mathbf p=c'\nabla U(0).
$$
左边矩阵可逆，因此 $\mathbf p=c'\mathbf w$，某个 $\mathbf w\in R^n$。在零处代值，得 $c=[U(0)-c'q(\mathbf w)]c'$，括号中的因子还原为 $1$。

反之，给定 $c=uc'$ 且 $u\in1+\mathfrak m$，可在 $1+\mathfrak m$ 中求平方根。具体从 $s_1=1$ 开始，若 $u-s_j^2\in\mathfrak m^j$，令 $s_{j+1}=s_j+(u-s_j^2)/(2s_j)$；分母为单位且新误差在 $\mathfrak m^{2j}\subseteq\mathfrak m^{j+1}$ 中。做至第 $N$ 层得到 $s^2=u$。代换 $\mathbf x\mapsto s\mathbf x$ 把 $q+c$ 送到 $u(q+c')$，给出带标记同构。$\square$

例如在 $k[t]/(t^3)$ 且特征不为 $2$ 时，$t^2$ 与 $2t^2$ 生成同一理想，但乘 $1+\mathfrak m$ 中的任何单位都不改动 $t^2$，故两者仍是不同的带标记形变。若比较的是保持函数值的带标记坐标变化，不允许乘方程单位，则临界值本身就必须相等。

## 习题

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在特征零下，令 $R=k[t]/(t^4)$，$F=x^2+tx+t^2+t^2x^2$。求临界点及临界值，给出一个带标记代换把 $F$ 化为 $x^2+c$，并判断形变是否平凡。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 设 $R=k[t]/(t^2)$ 且 $\operatorname{char}k\ne2$。不使用定理的归纳过程，直接写一个代换把 $xy+t(x^3+y^3)$ 化为 $xy$。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 在特征零下取 $R=k[t]/(t^4)$。比较 $q+t^2$、$q+t^2+2t^3$ 和 $q+2t^2$ 所定义的带标记超曲面：哪两个同构？写出相应的代换，并解释为什么第三个虽有相同的参数理想却不同构。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 特征 $2$ 时，取 $R=k[t]/(t^2)$、$f=x^2$，比较 $F=x^2+tx$ 与各 $x^2+c$（$c\in (t)$）。证明 $F$ 所定义的商与任何 $x^2+c$ 所定义的商都不带标记同构，并用导数解释前面证明的哪个步骤失效。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 取 $R=k[s,t]/(s,t)^3$ 且 $\operatorname{char}k\ne2$，$F=xy+sx+ty$。求临界值，分别考察 $s=0$、$t=0$、$s=t=u$（目标底环 $k[u]/(u^3)$）的形变。由此说明两个参数轴上都平凡，不推出整个形变平凡。

</div>
