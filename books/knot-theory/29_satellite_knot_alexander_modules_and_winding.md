# 第二十九章　把一条结藏进另一条结的管里，Alexander 模怎样改变

把一个图样结先放在实心环面里，再把整块实心环面沿伴随结弯曲，就得到卫星结。观察卫星结的无限循环覆盖时，走一次伴随结的子午线，不一定只前进一层；前进多少层，取决于图样横穿管截面的代数圈数。沿外边界拆开覆盖，就能分清哪些 Alexander 关系来自图样，哪些来自弯曲的管子。

## 29.1 外边界上，谁在数层，谁不数

取一个标准实心环面 $V\subset S^3$，其补外部 $W$ 也是实心环面。设 $P\subset\operatorname{int} V$ 是有向图样结，$Y=V\setminus\operatorname{int}N(P)$。记 $T=\partial V$，$T$ 上的 $\mu_V,\lambda_V$ 分别是子午线和将 $V$ 看作无结管时的首选经线。图样的绕数 $w$ 是 $[P]\in H_1(V;\mathbb Z)\cong\mathbb Z$ 的坐标，等价于 $P$ 与一张定向子午盘的代数交数。以下选定方向使 $w\ge0$。

将 $V$ 映到伴随结 $K$ 的管邻域，使 $\mu_V$ 对 $\mu_K$、$\lambda_V$ 对 $\lambda_K$，得到卫星结 $P(K)$。记 $U$ 为无结，则 $P(U)$ 是标准 $V$ 中原来的图样作为 $S^3$ 里的结。二者的外部沿外环面分解为
$$
E_{P(K)}=Y\cup_T E_K,\qquad E_{P(U)}=Y\cup_T W.
\tag{29.1}
$$
用与卫星结的链接数定义无限循环覆盖。它在 $\partial N(P)$ 的正子午线上取一，在 $T$ 上取 $\mu_V\mapsto w,\ \lambda_V\mapsto0$：第一项是子午盘的交数，第二项因首选经线在 $E_K$（替换为无结时在 $W$）中同调为零。两种链接同态在 $Y$ 上相同。为看这一点，可以将 $Y$ 视为二分支链环 $P\cup Q$ 的外部，其中 $Q$ 是 $W$ 的芯，$W=N(Q)$。链环外部的一阶同调由两条子午线自由生成（Alexander 对偶，坐标取与两个分支的链接数）。$Q$ 的子午线在 $T$ 上正是 $\lambda_V$，至多相差方向；因此两种同态都由 $\mu_P\mapsto1,\ \lambda_V\mapsto0$ 唯一决定。

## 29.2 非零绕数：伴随结的覆盖分成若干条独立长链

写 $\Lambda=\mathbb Z[t,t^{-1}]$，并把结 $J$ 的 Alexander 模记为 $A_J=H_1(\widetilde E_J;\mathbb Z)$，$t$ 作用为正向覆盖变换。若 $w>0$，在覆盖中取 (29.1) 两块的全原像。在 $E_K$ 上，链接同态为 $w$ 乘通常的结链接同态，因此全原像有 $w$ 个分支，每个都是 $E_K$ 自己的无限循环覆盖；$t$ 循环排列分支，而 $t^w$ 在一条分支内相当于一次通常覆盖变换。环面 $T$ 的全原像也有 $w$ 个分支，每个沿子午线展开为 $\mathbb R\times S^1$，其中的圆对应 $\lambda_K$。每条环面分支处于不同的一条 $E_K$ 覆盖分支上，故 $H_0(\widetilde T)\to H_0(\widetilde E_K^{\rm all})$ 是同构。这里的上标 $\mathrm{all}$ 区分取全原像和只取一条连通覆盖。

**定理 29.1（正绕数的 Alexander 模拼接）。** 以变量 $s$ 表示伴随结自身的覆盖变换，则
$$
A_{P(K)}\cong A_{P(U)}\oplus
\left(\Lambda\otimes_{\mathbb Z[s,s^{-1}],\,s\mapsto t^w} A_K\right),\qquad w>0.
\tag{29.2}
$$

**证明。** 沿 $T$ 的领圈使用 Mayer–Vietoris 序列。上述 $H_0$ 同构确保从 $H_1(\widetilde Y)\oplus H_1(\widetilde E_K^{\rm all})$ 到 $H_1(\widetilde E_{P(K)})$ 的箭头满射。另一方面，$H_1(\widetilde T)$ 的各个圆生成元都在 $\widetilde E_K^{\rm all}$ 中为零：$\lambda_K$ 可由结外部的一张 Seifert 曲面围成，此曲面内的每条闭路与结的链接数为零，因为可用曲面的法向稍作推离以避开原曲面。因此该曲面可以提升到某条覆盖分支，给出经线提升的边界。其他分支由覆盖变换得到同一结论。于是 Mayer–Vietoris 所作的商只影响 $H_1(\widetilde Y)$。

若将 $E_K$ 换成 $W$，其全原像同样有 $w$ 条分支，且每条是实心环面沿芯线方向展开成的 $\mathbb R\times D^2$，没有一次同调。两次拼接在 $\widetilde Y$ 侧取的是同一个商，正好给 $A_{P(U)}$。伴随项的模结构由分支循环给出：选第零条分支的元素作为 $1\otimes a$，其余 $t^j\otimes a$ 放在第 $j$ 条分支（$0\le j<w$），而从末支跨回时由关系 $t^w\otimes a=1\otimes sa$ 补上伴随结的通常覆盖变换。这个映射在各支的阿贝尔群上逐支为同构，因而给出 (29.2)。

## 29.3 零绕数不是“零条分支”

若 $w=0$，$T$ 和 $E_K$ 上的限制同态都为零，所以各自的全原像是被 $t$ 平移的一列原空间，而非无穷循环的连通条带。$H_0$ 同构仍然成立。此时外部全原像的一次同调为 $\Lambda$，由零层的 $\mu_K$ 生成；边界原像的一次同调为 $\Lambda^2$，由零层的 $\mu_V,\lambda_V$ 生成，映到外部一侧分别为 $1,0$。

**命题 29.2（零绕数的消去）。** 若 $w=0$，则 $A_{P(K)}\cong A_{P(U)}$。

**证明。** 记 $a,b$ 为零层 $\mu_V,\lambda_V$ 在 $H_1(\widetilde Y)$ 中的像。用一侧带负号的拼接映射，Mayer–Vietoris 给出
$$
\frac{H_1(\widetilde Y)\oplus\Lambda}{\langle (a,-1),(b,0)\rangle_\Lambda}.
$$
映射 $(y,c)\mapsto [y+ca]$ 将这个商同构到 $H_1(\widetilde Y)/\Lambda b$：第一关系消去第二个直和坐标，第二关系恰消去 $b$。换成 $W$ 后，外部一侧仍有相同的子午线生成元及零经线，故结果同构。

**推论 29.3（卫星多项式）。** 以 $\doteq$ 表示相差 $\pm t^j$ 的 Laurent 单位，有
$$
\Delta_{P(K)}(t)\doteq\Delta_{P(U)}(t)\Delta_K(t^w),\qquad w\ge0.
\tag{29.3}
$$

**证明。** 当 $w>0$ 时，伴随项的呈示由原矩阵作 $s=t^w$ 得到；也可见 $\Lambda$ 是原 Laurent 环上的自由模，有基 $1,t,\ldots,t^{w-1}$。按[第八章的方阵呈示](08_infinite_cyclic_cover_and_alexander_polynomial.md)，(29.2) 的直和取块对角呈示，行列式相乘。零绕数时用命题 29.2，再用 $\Delta_K(1)$ 是一个单位。这个公式是模及多项式层面的分离，并不意味着卫星结的几何被两个多项式完全确定。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 取图样 $P$ 为 $V$ 的定向芯线，证明 $w=1$，并直接从覆盖中的 $\widetilde Y$ 检查图样项为零。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 某图样绕数为三，已知 $\Delta_{P(U)}(t)\doteq t^2-t+1$，而 $\Delta_K(t)\doteq t^2-3t+1$。求卫星的一个多项式代表、跨度和 $t=-1$ 处的绝对值。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 设 $d(J)=|\Delta_J(-1)|$。从 (29.3) 比较 $w$ 为偶数、奇数时 $d(P(K))$ 各依赖什么，注意 $w=0$ 也属偶数情形。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 从 $w=0$ 时的拼接商直接证明 $(y,c)\mapsto[y+ca]$ 是同构，给出逆映射；说明为什么不能把零绕数解释为“没有任何外部原像”。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 另取绕数为 $v$ 的图样 $Q$，先在 $K$ 的管上作 $Q(K)$，再把它当伴随结作 $P(Q(K))$。用三个原多项式写出结果。若 $Q$ 的绕数为零，哪些项消失？

</div>
