# 第五十一章　环面簇的完备性与纤维：赋值向量如何找到正确仿射图

知道一个态射是否沿各锥延拓之后，还应区分哪些环面簇整体是适当的，以及态射的纤维会在哪里改变形状。本章用离散赋值的格向量证明完备扇面与适当环面簇等价，先处理泛点位于稠密环面的情形，再通过轨道闭包的商扇面处理一般泛点。最后证明分裂满格映射在目标稠密环面上给出乘积纤维，并逐图计算平面吹起的例外纤维。

## 51.1 轨道闭包的商扇面

沿用第五十章记号，给定扇面 $\Sigma$ 及其锥 $\sigma$。令 $N_\sigma=N\cap\operatorname{span}_\mathbb R\sigma$，商格 $\bar N=N/N_\sigma$ 为自由阿贝尔群，$\pi:N_\mathbb R\to\bar N_\mathbb R$ 为投影。定义
$$
 \operatorname{Star}_\Sigma(\sigma)=
 \{\pi(\tau):\tau\in\Sigma,\ \sigma\preceq\tau\},
 \tag{51.1}
$$
其中 $\sigma\preceq\tau$ 表示 $\sigma$ 是 $\tau$ 的面。这个集合是 $\bar N$ 上的扇面。具体地，对于包含 $\sigma$ 的锥 $\tau$，有 $\tau\cap\operatorname{span}\sigma=\sigma$，因此 $\pi(\tau)$ 强凸（若两像向量相加为零，则其原像之和属于 $\sigma$，面性质迫使均属于 $\sigma$）。有理性从格投影得到。若 $\tau,\eta$ 都包含 $\sigma$，且 $x\in\tau,y\in\eta$ 像相同，则 $x+r_1=y+r_2$ 对某 $r_1,r_2\in\sigma$ 成立，故公共像可由 $\tau\cap\eta$ 中的点代表。于是 $\pi(\tau)\cap\pi(\eta)=\pi(\tau\cap\eta)$。含 $\sigma$ 的面由在 $\sigma$ 上取零的非负支撑函数切出，等价于商锥的面。这验证了全部扇面条件。

记 $V(\sigma)=\overline{O_\sigma}$ 为关联轨道的闭包。在图 $U_\tau$ 中若 $\sigma\preceq\tau$，其坐标环由商去所有在 $\sigma$ 上不恒为零的单项式得到
$$
 k[\tau^\vee\cap M\cap\sigma^\perp].
 \tag{51.2}
$$
理由是由第五十章指定点及等变性，轨道 $O_\sigma$ 恰在 $\sigma^\perp$ 中的字符上取非零值；非零支撑形成面，第三十九章的轨道闭包描述给出该单项式理想。若 $\tau$ 不含 $\sigma$，$U_\tau$ 中的轨道对应 $\tau$ 的面，无任何含 $\sigma$ 的锥，故与闭包不交。商格 $\bar N$ 的对偶为 $\bar M=M\cap\sigma^\perp$，而 $\pi(\tau)^\vee$ 在这里恰给 $\tau^\vee\cap\sigma^\perp$，所以各图 (51.2) 正是商扇面的坐标环。局部化沿公共面相容，因而
$$
 \boxed{V(\sigma)\cong X_{\operatorname{Star}_\Sigma(\sigma)}.}
 \tag{51.3}
$$
其稠密环面为 $O_\sigma$；因此研究任意轨道闭包仍是同一类环面簇，只是格变小。

## 51.2 完备扇面的商扇面仍完备

称扇面完备，若所有锥之并 $|\Sigma|=\bigcup_{\tau\in\Sigma}\tau$ 等于整个 $N_\mathbb R$。设 $\Sigma$ 完备、$\sigma$ 任意，证明 (51.1) 完备。

零锥的情形商扇面即原扇面。对非零锥，取 $v$ 在 $\sigma$ 的相对内部。给任意 $\bar w\in\bar N_\mathbb R$，任选代表 $w\in N_\mathbb R$。对每个正整数 $k$，$w+kv$ 都位于某个锥中。扇面有限，所以有固定锥 $\tau$ 包含无穷多个 $w+kv$，取对应 $k\to\infty$。由于 $\tau$ 是闭锥，除以 $k$ 后极限 $v$ 仍在 $\tau$。交 $\sigma\cap\tau$ 为 $\sigma$ 的面且含其相对内部点 $v$，故整个 $\sigma$ 包含于 $\tau$。于是 $\bar w=\pi(w+kv)\in\pi(\tau)$，而该投影正是商扇面的一个锥。任意 $\bar w$ 都被覆盖，得完备性。

## 51.3 赋值向量及适当性的充要条件

我们使用概形论的标准离散赋值判据：对域上有限型分离概形，若任意离散赋值环 $R$ 及其分式域 $K$ 给出的交换图（$R$ 为 $k$-代数、$K$ 点到该概形）均有唯一延拓为 $R$ 点，则结构态射适当；反过来也成立。这里域是 Noether 底空间，有限型已保证该版本适用。本章所证明的是这个判据在有限扇面上的具体化，而不把一般适当性理论重新证明一遍。

对一个稠密环面点 $p\in T_N(K)$，它对应群同态 $M\to K^\times$、$m\mapsto\chi^m(p)$。把离散赋值 $\operatorname{ord}_R:K^\times\to\mathbb Z$ 与之复合，得整数线性同态 $M\to\mathbb Z$，故对应一个格向量 $v_p\in N$：
$$
 \langle m,v_p\rangle=\operatorname{ord}_R(\chi^m(p)).
 \tag{51.4}
$$
对任何指定锥 $\tau$，$p$ 能延至 $U_\tau$ 上的 $R$ 点，当且仅当 $v_p\in\tau$。事实上延拓等价于所有 $m\in\tau^\vee\cap M$ 的字符值属于 $R$，等价于 (51.4) 非负，最后由双对偶性等价于 $v_p\in\tau$。在成立时，直接把每个字符的原值视为 $R$ 中元素，乘法相容性定义了单子环同态 $k[S_\tau]\to R$。它不需要取根或修改一般单位系数。

**定理。** 对有限有理强凸扇面 $\Sigma$，结构态射 $X_\Sigma\to\operatorname{Spec}k$ 适当，当且仅当 $\Sigma$ 完备。

必要性：若 $|\Sigma|\ne N_\mathbb R$，有限个闭锥之并的补集为非空开集，故含有有理向量。乘一个正整数，得到 $v\in N$ 且 $v\notin|\Sigma|$。取 $R=k[[t]]$、$K=k((t))$，令 $p$ 为环面上的一参数 $K$ 点，字符值为 $t^{\langle m,v\rangle}$。若 $X_\Sigma$ 适当，存在延拓。其特殊点落在某个仿射图 $U_\tau$，而 $\operatorname{Spec}R$ 中含特殊点的开集包含全部谱，所以延拓落在该图；由 (51.4) 这迫使 $v\in\tau$，矛盾。

充分性：先设泛点在稠密环面 $T_N(K)$，由完备性可选 $\tau$ 含 $v_p$，从 (51.4) 得到延拓。一般的 $K$ 点位于唯一轨道 $O_\sigma$（这些轨道是定义在 $k$ 上的分层，按非零字符支撑判定，对任意域扩张均成立）。由 (51.3)，它也是轨道闭包 $V(\sigma)$ 的稠密环面 $K$ 点，而其商扇面按 51.2 完备。应用刚证明的环面泛点情形于该商扇面，使它延拓到 $V(\sigma)$，再复合闭嵌入得到 $X_\Sigma$ 上的延拓。因第五十章已证 $X_\Sigma$ 分离，两个在泛点相同的延拓必相同。于是全部所需的离散赋值环图均有唯一延拓，由判据得到适当性。

这里完备性是扇面的支撑覆盖条件，适当性是概形结构态射性质，已证明二者等价。它没有断言每个完备扇面都存在严格凸支撑函数，即没有把适当性偷换成射影性。第四十八章的射影嵌入条件要求更多信息。

## 51.4 分裂满格映射在稠密环面上的纤维

设格同态 $\varphi:N\to N'$ 与源、目标扇面 $\Sigma,\Delta$ 相容，令 $f:X_\Sigma\to X_\Delta$ 为相应态射。记
$$
 \Sigma_0=\{\sigma\in\Sigma:\varphi_\mathbb R(\sigma)=0\}.
$$
它是位于 $\ker\varphi_\mathbb R$ 中的子扇面。第五十章的轨道公式表明，源轨道 $O_\sigma$ 映入目标环面 $T_{N'}$ 当且仅当 $\sigma\in\Sigma_0$。于是
$$
 f^{-1}(T_{N'})=\bigcup_{\sigma\in\Sigma_0}U_\sigma.
 \tag{51.5}
$$
这里右侧为开集，因为每个 $\sigma$ 中的所有面同样映到零锥，故这些图内所有轨道都映入环面；反过来，每个映入环面的轨道所属锥就在 $\Sigma_0$ 中。

再假设 $\varphi$ 是满格同态。因为 $N'$ 自由，取分裂 $N=K\oplus N'$，$K=\ker\varphi$，使 $\varphi$ 为投影。对偶相应分解 $M=M_K\oplus M'$。对于 $\sigma\in\Sigma_0$，因为 $\sigma$ 位于 $K_\mathbb R$，对该锥非负的条件只涉及 $M_K$ 坐标，故
$$
 k[\sigma^\vee\cap M]\cong
 k[\sigma^\vee_K\cap M_K]\otimes_k k[M'] .
$$
在这个等式中目标环面的拉回恰为第二因子的嵌入，且沿面局部化只作用于第一因子，因此粘合得到
$$
 \boxed{f^{-1}(T_{N'})\cong X_{\Sigma_0,K}\times_k T_{N'},}
 \tag{51.6}
$$
其中 $X_{\Sigma_0,K}$ 是在核格 $K$ 上取相同子扇面所得环面簇。这个同构依赖所选格分裂，但由此可得每个目标环面几何点的纤维皆同构于核扇面的簇。

必须强调格满射条件。若格映射仅在实向量空间上满射，例如格乘 $d>1$ 在一维环面上给 $t\mapsto t^d$，纤维群概形可能有 $d$ 阶有限核，正特征下甚至可非约化，不能套用 (51.6) 断言环面纤维就是单点。

## 51.5 边界纤维的跳变：平面点吹起

取 $N=\mathbb Z^2$，目标第一象限扇面 $\Delta$，源扇面 $\Sigma$ 以射线 $(1,1)$ 细分第一象限；格映射是恒等。目标环面纤维为单点，因为核格为零。对源锥 $\langle(1,0),(1,1)\rangle$，对偶单子的基由与两条射线的配对矩阵为单位矩阵确定：与 $(1,0)$ 配对一、与 $(1,1)$ 配对零给 $(1,-1)$；与 $(1,0)$ 配对零、与 $(1,1)$ 配对一给 $(0,1)$。于是仿射图坐标为
$$
 u=x/y,\quad y,\qquad f(u,y)=(uy,y)
$$
（$x,y$ 为目标坐标）。另一锥 $\langle(1,1),(0,1)\rangle$ 的坐标为 $x,v=y/x$，映射为
$$
 f(x,v)=(x,xv).
$$
二者沿公共射线图粘合，在重叠上 $u,v$ 都可逆且 $uv=1$。目标原点纤维由理想 $(x,y)$ 定义，第一图拉回为 $(uy,y)=(y)$，第二图为 $(x,xv)=(x)$，纤维分别是 $\operatorname{Spec}k[u]$ 和 $\operatorname{Spec}k[v]$。重叠按 $v=u^{-1}$ 粘合，正得 $\mathbb P^1$。因此例外纤维不仅在集合意义下含新射线的一维轨道，它的概形结构也确为约化射影直线。

在非原点区域，若 $y\ne0$ 可用第一图且 $u=x/y$ 唯一；若 $x\ne0$ 可用第二图且 $v=y/x$ 唯一。因此整个非原点区域上态射为同构。这一计算示范了扇面相容性与轨道信息可提示纤维何处改变，而纤维的概形结构仍应通过具体坐标环商来核验。

## 习题

<div data-mb-exercise="ch51-ex01">

用 (51.4) 及完备扇面判据证明 $\mathbb A^1$ 不适当、$\mathbb P^1$ 适当。给出一个不能延拓到 $\mathbb A^1$ 的 Laurent 一参数点。

</div>

<div data-mb-exercise="ch51-ex02">

设 $\Sigma$ 是射影平面的标准扇面，三条射线为 $(1,0),(0,1),(-1,-1)$，极大锥由相邻两条射线生成。取 $\sigma=\langle(1,0)\rangle$，计算商扇面及轨道闭包。

</div>

<div data-mb-exercise="ch51-ex03">

源扇面为 $\mathbb P^1\times\mathbb A^1$ 的乘积扇面，目标为 $\mathbb A^1$，格映射为投影 $(a,b)\mapsto b$。利用 51.4 描述目标稠密环面上的纤维，并直接判断零点纤维。

</div>

<div data-mb-exercise="ch51-ex04">

取格映射 $\mathbb Z\to\mathbb Z$ 为乘三，源、目标皆为 $\mathbb P^1$ 的通常扇面。验证其扇面相容性、描述目标 $1$ 上的纤维概形，并比较特征三与非特征三情形。

</div>

<div data-mb-exercise="ch51-ex05">

在第五十一章的平面吹起细分中，目标点 $(0,y_0)$ 且 $y_0\ne0$ 的纤维在第一仿射图中由什么方程定义？它会与第二仿射图相交吗？再验证原点纤维的两个仿射图确按反演坐标粘合。

</div>
