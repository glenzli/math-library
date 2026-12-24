# 第三十九章　一份秩一局部系统怎样从曲面搬到 Jacobian

曲面上的一维平行运输沿不同闭路给出不同标量，但这些标量相乘时并不记得闭路的顺序。因而真正需要保存的不是全部基本群，而是它的交换化。Jacobian 的基本群恰好保存了这些整周期。本章沿闭路积分把两个群辨认，再把局部系统在相加时的乘法结构写出来；最后通过胞腔上同调检验，搬过去的是局部系统，不是整个空间的拓扑。

## 39.1　周期格保存了全部整数一维同调

设 $X$ 为紧连通复黎曼曲面，亏格为 $g$，选基点 $p_0$。用《黎曼曲面》第九、二十章的归一全纯微分 $\boldsymbol\omega=(\omega_1,\ldots,\omega_g)$、辛同调基 $(a_i,b_i)_{1\le i\le g}$ 与周期矩阵 $\Omega$。我们使用归一周期为 $a_i$ 对应标准基向量、$b_i$ 对应 $\Omega$ 的第 $i$ 列，以及 $\operatorname{Im}\Omega$ 正定。这给出
$$
 J=\mathbb C^g/\Lambda,\qquad \Lambda=\mathbb Z^g+\Omega\mathbb Z^g,\qquad
 A_0(p)=\left[\int_{p_0}^{p}\boldsymbol\omega\right].
$$
亏格零时 $J$ 是一个点。直观上，$A_0$ 只记录积分模掉周期后的结果；沿着一条闭路追踪它的升举，恰好可以把被模掉的那份周期捡回来。

**命题 39.1（Abel–Jacobi 对基本群的作用）。** 识别 $\pi_1(J,0)$ 与 $\Lambda$ 后，$A_0$ 诱导的基本群同态是
$$
 \pi_1(X,p_0)\longrightarrow H_1(X;\mathbb Z)
       \xrightarrow{\;\simeq\;}\Lambda,\qquad [\gamma]\longmapsto
       \int_\gamma\boldsymbol\omega .
\tag{39.1}
$$

**证明。** $\mathbb C^g$ 是 $J$ 的通用覆盖，闭路对应的格元是升举终点与起点之差。沿原曲面的闭路移动积分上限，从零出发的升举就是不断累积的路径积分，所以终点恰是该闭路的周期。因为 $\omega_i$ 闭，周期只依赖整同调类。在上述基上，中间箭头为 $(u,v)\mapsto u+\Omega v$。按定义它满射到 $\Lambda$；若为零，虚部给 $\operatorname{Im}\Omega\,v=0$，故 $v=0$，再得 $u=0$。因此确是整格同构，而不只是实向量空间维数吻合。$\square$

## 39.2　局部系统的乘法不是额外公理

复秩一局部系统 $E$ 由秩一平行运输的 单值化字符（monodromy，记录闭路运输的标量） $\chi:\pi_1(X,p_0)\to\mathbb C^\times$ 描述。目标群交换，故它唯一经过 $H_1(X;\mathbb Z)$；由 (39.1) 又唯一成为格上的字符 $\overline\chi:\Lambda\to\mathbb C^\times$。设 $L_{\overline\chi}$ 是 $J$ 上对应的局部系统，则 $A_0^*L_{\overline\chi}\simeq E$。此时的唯一性是同构类意义；给 $E$ 在基点选定一份标架，才得到保持标架的唯一拉回同构。

可以在覆盖上直接构造 $L=L_{\overline\chi}$：让 $\lambda\in\Lambda$ 作用为
$$
 (w,z)\longmapsto(w+\lambda,\overline\chi(\lambda)^{-1}z)
 \quad\text{于 }\mathbb C^g\times\mathbb C .
$$
取商并沿覆盖上常截面作平行运输。沿格元 $\lambda$ 的环路将 $[0,z]$ 运到 $[\lambda,z]=[0,\overline\chi(\lambda)z]$，故得到的字符正是 $\overline\chi$，没有把方向误取成倒数。零点的标架由 $[0,1]$ 固定。

若 $m:J\times J\to J$ 是加法，覆盖上的 $(w_1,z_1),(w_2,z_2)\mapsto(w_1+w_2,z_1z_2)$ 与格作用相容，因为 $\overline\chi(\lambda_1+\lambda_2)=\overline\chi(\lambda_1)\overline\chi(\lambda_2)$。它诱导
$$
 \mu_L:L\boxtimes L\xrightarrow{\ \simeq\ }m^*L.
\tag{39.2}
$$
这里 $L\boxtimes L$ 是两个投影拉回的张量积。三重相加的两个次序都来自普通乘法 $z_1z_2z_3$，故严格相干；交换两个点也相容，零点标架给单位。哪怕字符不取单位模值，同一构造也成立。下一章的 Hecke 本征同构，将只是把 (39.2) 拉回到一个具体的加法图。

## 39.3　拉回的上同调不等于原空间的上同调

一个容易忽略的区别是：秩一字符能无损搬运，却不表示 $X$ 与 $J$ 的带系数上同调相同。设 $\chi$ 非平凡。把 $J$ 按实环面写成 $2g$ 个圆的积，其局部系统分解为圆上的外积。一个 monodromy 非平凡的圆的胞腔上链为两项复形 $\mathbb C\xrightarrow{\alpha-1}\mathbb C$（依方向也可用 $\alpha^{-1}-1$），故可缩。整个张量上链也可缩，所以 $H^*(J;L)=0$。

对 $X$ 则有一个顶点、$2g$ 条边、一个面，附着词为 $\prod_i[a_i,b_i]$。以 $\alpha_i=\chi(a_i)^{-1},\beta_i=\chi(b_i)^{-1}$ 作覆盖上上链的等变标量，对应的两次余边界为
$$
 \mathbb C\xrightarrow{\ ((\alpha_i-1,\beta_i-1))_i\ }
 \mathbb C^{2g}\xrightarrow{\ ((1-\beta_i,\alpha_i-1))_i\ }
 \mathbb C.
\tag{39.3}
$$
第一箭头来自一条边的终点减起点。第二箭头对每个交换子单独算：在 $aba^{-1}b^{-1}$ 中，第一条边正向系数是 $1$，反向边的起正向位置乘 $\beta$，贡献 $-\beta$；第二条边正向的前缀是 $a$，反向的起正向位置字符为 $1$，故系数 $\alpha-1$。前面完整交换子字符都为一，不改变这两项。非平凡字符使两箭头都秩一，故
$$
 H^0(X;E)=H^2(X;E)=0,\qquad \dim H^1(X;E)=2g-2 .
$$
例如 $g>1$ 时后者非零。此前的搬运结论确切地描述了秩一局部系统及其 monodromy，并未把整个空间替换成环面。

## 习题

[查看本章题解](SOLUTIONS.md#第三十九章)

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 在亏格二取 $\chi(a_1)=2,\chi(a_2)=3,\chi(b_1)=-1,\chi(b_2)=5$。写出任意格元 $u+\Omega v$ 的 $\overline\chi$，并在 $u=(2,-1),v=(-3,1)$ 时求值。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 令 $T_c(w)=w+c$ 为 $J$ 上平移。用 (39.2) 说明 $T_c^*L$ 与 $L$ 只差哪份常值线，并解释为何不选常值线标架便没有指定的标量归一。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 对任一整数 $r$，求倍乘 $[r]:J\to J$ 拉回的 $[r]^*L$ 的字符，并解释 $r=-1,0,2$ 三种情况。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 亏格二时令 $\chi(a_1)=2$，其他三个生成元字符均为 $1$。用 (39.3) 明写出 $H^1(X;E)$ 的一组类，再比较 $H^1(J;L)$。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 对平凡局部系统，在亏格二比较 $H^2(X;\mathbb C)$ 与 $H^2(J;\mathbb C)$ 的维数。解释为什么 (39.1) 不会迫使它们相同。

</div>
