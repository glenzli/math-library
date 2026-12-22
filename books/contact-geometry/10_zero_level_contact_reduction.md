# 第十章　接触约化：先把对称方向送进接触平面

上一章是沿 Reeb 圆取商：接触一形式在圆方向上取 $1$，所以本身不能下沉，只有外微分下沉。现在换成另一种对称，它的轨道方向在某些点恰好落入接触平面。只保留这些点，再沿对称轨道取商，一形式就可以下沉。关键不只是「能下沉」，还要查清它的外微分在缩小后的平面上是否丢失了更多方向。

## 10.1 读出轨道速度在接触形式里的分量

设紧 Lie 群 $G$ 左作用于接触流形 $(M^{2n+1},\alpha)$。先假设作用**严格**保形式，即每个 $g\in G$ 满足 $g^*\alpha=\alpha$。对 Lie 代数 $A\in\mathfrak g$，记基本向量场 $A_M(p)=\frac{\mathrm d}{\mathrm dt}\big|_{t=0}\exp(tA)\cdot p$。定义接触动量映射 $J:M\to\mathfrak g^*$：
$$
J_A(p):=\langle J(p),A\rangle=\alpha_p(A_M(p)).
\tag{10.1}
$$
这里选 $J_A$ 为直接读数；若要把它改写成第四章的辛 Hamilton 约定，稍后会多一个负号。

**引理 10.1（严格作用的动量微分）。** 有
$$
\mathrm dJ_A=-\iota_{A_M}\mathrm d\alpha,\qquad
J(gp)(A)=J(p)(\operatorname{Ad}_{g^{-1}}A).
\tag{10.2}
$$
特别地，$Z:=J^{-1}(0)$ 在 $G$ 下不变；$R_\alpha$ 在 $J$ 的每一光滑等值子流形处与它相切。

**证明。** 对作用的保形式恒等式求导，用 Cartan 公式即给第一式。对第二式，把 $A_M(gp)$ 经 $g^{-1}$ 拉回，它变为 $(\operatorname{Ad}_{g^{-1}}A)_M(p)$；严格不变性再给读数恒等。最后 $\mathrm dJ_A(R_\alpha)=-\mathrm d\alpha(A_M,R_\alpha)=0$。Reeb 的局部流保留每个 $J_A$，故保持等值集，并在等值集为子流形时给出相切。

## 10.2 零层为什么留下接触形式

**定理 10.2（自由零层的接触约化）。** 若 $Z$ 非空，且 $G$ 在 $Z$ 上作用自由，令 $k=\dim G$。则 $0$ 是 $J$ 的正则值，$Z/G$ 是维数 $2(n-k)+1$ 的光滑流形。若 $i:Z\hookrightarrow M$、$\varpi:Z\to Z/G$，则存在唯一接触形式 $\alpha_{\rm red}$ 满足
$$
\varpi^*\alpha_{\rm red}=i^*\alpha .
\tag{10.3}
$$
其 Reeb 场正是 $R_\alpha|_Z$ 的投影。

**证明。** 取 $p\in Z$，记 $\xi_p=\ker\alpha_p$、$\omega_p=\mathrm d\alpha_p|_{\xi_p}$、$L_p=\{A_M(p):A\in\mathfrak g\}$。由定义 $L_p\subset\xi_p$。自由作用使 $A\mapsto A_M(p)$ 单射：若基本向量在 $p$ 为零，则由流的唯一性，其整条一参数子群固定 $p$。$\omega_p$ 非退化，因此由 (10.2)，若一项线性组合 $\mathrm dJ_A|_{\xi_p}$ 恒为零，便有 $A_M(p)=0$，即 $A=0$。所以 $\mathrm dJ_p|_{\xi_p}$ 已满射，$Z$ 是余维 $k$ 的子流形。由于 $G$ 紧且在 $Z$ 上自由，商定理给光滑主丛 $\varpi$，再减去 $k$ 个维数。

轨道方向属于 $TZ$，所以 $\mathrm dJ_A$ 在 $L_p$ 上为零。式 (10.2) 说明 $L_p$ 是 $\omega_p$ 的各向同性子空间。若
$$
L_p^{\omega_p}=\{v\in\xi_p:\omega_p(\ell,v)=0\ \text{对所有 }\ell\in L_p\},
$$
则
$$
T_pZ=\mathbb R R_\alpha(p)\oplus L_p^{\omega_p}.
\tag{10.4}
$$
另一方面，$i^*\alpha$ 在轨道方向取零且不变，在局部主丛坐标下，其余分量独立于群坐标，故唯一地下沉为 (10.3)。这里用的是引理 9.1 的同一证明：可沿任意群方向收缩，取局部截面便得唯一性。商中的接触平面候选正是 $L_p^{\omega_p}/L_p$。

在辛向量空间内，$\dim L_p^{\omega_p}=2n-k$ 且 $(L_p^{\omega_p})^{\omega_p}=L_p$，因为原二形式把向量空间同对偶空间同构，而条件是消去一个 $k$ 维子空间。于是 $\omega_p|_{L_p^{\omega_p}}$ 的核恰是 $L_p$；商平面上的 $\mathrm d\alpha_{\rm red}$ 非退化，由第三章的线性判据，$\alpha_{\rm red}$ 确为接触形式。$R_\alpha$ 被严格接触微分同胚保留（定义的两条方程唯一确定它），因此可投影；它在 $\alpha_{\rm red}$ 上取 $1$，与 $\mathrm d\alpha_{\rm red}$ 的收缩为零，故是约化的 Reeb 场。

**命题 10.3（为什么零值与正倍数相容）。** 如果紧群只保持接触平面和其共定向，仍可选到严格不变的正比例接触形式。用两份这样的形式得到同一零层，约化接触分布也相同。

**证明。** 若 $g^*\alpha=f_g\alpha$ 且 $f_g>0$，对归一化 Haar 测度平均，得到 $\bar\alpha=(\int_G f_g\,\mathrm dg)\alpha$。平均因 Haar 不变而严格不变；系数平滑且正，故仍为给定共定向的接触形式。若两份不变形式相差 $f>0$，则 $f$ 也不变，$J'_A=fJ_A$，零集一样；在该集上 $f$ 下沉成 $\bar f$，(10.3) 给 $\alpha'_{\rm red}=\bar f\,\alpha_{\rm red}$。因此保留下来的是分布，非归一化的 Reeb 速度未必相同。

若 $J=\mu\ne0$，至少某个 $A$ 满足 $J_A=\mu(A)\ne0$，限制的一形式便不会消去整个 $G$ 的轨道方向；非零层还未必在全群作用下不变。这些都不是换一个动量零点的记号所能修复的。

## 10.3 两种先后顺序给出同一份形式

**命题 10.4（约化与辛化交换）。** 在定理 10.2 的情形，先辛化再取辛零约化，得到约化接触流形的辛化，带同一个辛形式。

**证明。** 按第四章，在 $(0,\infty)\times M$ 上置 $\lambda=r\alpha$、$\Omega=\mathrm d\lambda$，让 $G$ 不动 $r$。基本向量场严格保 $\lambda$，于是 $\iota_{A_M}\Omega=-\mathrm d(rJ_A)$。在本书 $\iota_{X_K}\Omega=\mathrm dK$ 的约定中，辛动量即 $-rJ$，它的零层是 $(0,\infty)\times Z$。该层取商给 $(0,\infty)\times(Z/G)$；由 (10.3)，$r\alpha$ 的限制正是 $r\alpha_{\rm red}$ 的拉回。外微分后，$\Omega$ 的限制是 $\mathrm d(r\alpha_{\rm red})$ 的拉回，后者就是约化的辛形式。非退化也可直接由接触形式的辛化楔幂看见，不需另判商上的核。

**命题 10.5（规则 Reeb 情形与底面辛约化）。** 另设 $\alpha$ 已按第九章归一化，使 Reeb 圆自由，记 $\pi:M\to B$、$\pi^*\omega=\mathrm d\alpha$。$J$ 沿圆不变，写作 $J=j\circ\pi$。若 $G$ 在 $j^{-1}(0)$ 上也作用自由，则约化形式 $\alpha_{\rm red}$ 仍有自由 Reeb 圆，底面正是 $j^{-1}(0)/G$，其曲率等于由 $\omega$ 下沉的辛约化形式。

**证明。** 严格 $G$ 作用保 Reeb 场，所以两种作用交换，$G$ 下沉到底面；式 (10.2) 与局部截面给 $\mathrm dj_A=-\iota_{A_B}\omega$，$-j$ 是本书约定的底面辛动量。对 $J=j\circ\pi$ 有 $Z=\pi^{-1}(j^{-1}(0))$，因 $\pi$ 是下沉映射，正则性在两层相互推出；底面作用自由也保证上层在 $Z$ 自由。

在 $Z/G$ 上，若某个 Reeb 圆元素满足 $p\cdot e^{it}=g p$，投影到 $B$ 后有 $g\pi(p)=\pi(p)$，故 $g$ 为单位元，再由原来圆作用自由得 $e^{it}=1$。因此圆作用仍自由，且由定理 10.2 的末尾知生成场是约化 Reeb。两个商次序都把恰同的点认作同一点，光滑结构由局部截面和商下沉映射一致，故得到相同底面。最后比较 $Z$ 上 $\mathrm d\alpha$ 的限制：沿接触路径它拉回 $\mathrm d\alpha_{\rm red}$，沿底面路径它拉回 $\omega|_{j^{-1}(0)}$。既然两个方向都能下沉，最终二形式的两次拉回相同；由下沉映射拉回单射，两者相等。

**例题 10.6（用相反相位去掉一个角）。** 在 $S^5\subset\mathbb C^2\times\mathbb C$ 取标准形式 $\alpha=\operatorname{Im}(\overline v\cdot\mathrm dv+\overline w\,\mathrm dw)$。让 $\mathbb T$ 同相位转动 $v$、反相位转动 $w$。其动量 $|v|^2-|w|^2$ 在零层给 $|v|=|w|=1/\sqrt2$，动作自由。在零层写 $u=\sqrt2\,v\in S^3$、$s=\sqrt2\,w\in S^1$，则商映射可写成 $(u,s)\mapsto su$：每个轨道恰与 $s=1$ 的截面相交一次。由
$$
\operatorname{Im}(\overline{su}\cdot\mathrm d(su))
=\operatorname{Im}(\bar u\cdot\mathrm du)+\operatorname{Im}(\bar s\,\mathrm ds)
$$
可知商是 $S^3$，其接触形式是标准形式的 $\tfrac12$ 倍。不难直接解释该系数：原 Reeb 流同时转动 $u,s$ 的相位，商坐标 $su$ 就以原角速度的两倍转动，所以新最小周期为 $\pi$。原 Reeb 圆虽自由，约化后却有核 $\{1,-1\}$，因为本例的底面 $G$ 作用并不自由；这说明命题 10.5 的底面自由假设确实发挥作用。

参阅 [Lerman，*Contact cuts*](https://arxiv.org/abs/math/0002041) 的零层构造。若只剩有限稳定子或稳定子维数发生变化，需要相应的轨道空间理论；本章的接触流形结论并不把这些情形包含进去。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 在 $J^1(Q\times\mathbb T)$ 上取 $\alpha=\mathrm dz-\lambda_Q-p_\theta\,\mathrm d\theta$，其中 $\lambda_Q$ 是 $T^*Q$ 的典范一形式。令圆群只平移 $\theta$。计算零层与约化形式，验证所得 Reeb 场。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 对标准 $S^3\subset\mathbb C^2$，分别让圆群按整数权重 $(1,1)$ 和 $(1,-1)$ 作用。第一种约化为什么没有点？第二种是什么圆、什么一形式？直接算第二种约化 Reeb 周期。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 在 $S^5$ 的标准接触形式上，让圆群按权重 $(1,2,-2)$ 作用。证明零是正则值，但零层不是自由作用；找出两类点的稳定子。为什么只验 $\mathrm dJ\ne0$ 不足以调用定理 10.2？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 在 $P=\mathbb T_t\times(T^*\mathbb T_\theta\times\mathbb R^2_{x,y})$ 上取 $\alpha=\mathrm dt-p\,\mathrm d\theta+x\,\mathrm dy$。$G=\mathbb T$ 只平移 $\theta$。按命题 10.5 的两个次序分别求商，并给出约化后的联络和曲率。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 对自由零层，将严格不变的 $\alpha$ 换成 $f\alpha$，其中 $f$ 严格正且 $G$ 不变。记约化后下沉的函数为 $\bar f$。给出两份约化接触形式辛化之间保持尺度一形式的映射，并说明为什么同一个映射也来自在原辛化空间先变换尺度再取商。

</div>
