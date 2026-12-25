# 研究资料与来源

## 第十、十一章

- John M. Lee，[Introduction to Riemannian Manifolds](https://link.springer.com/book/10.1007/978-3-319-91755-9)，第 2 版，Springer，2018。对照第 7 章（Curvature，第 193–224 页）与第 10 章（Jacobi Fields，第 283–317 页）。本书的曲率符号以式 (10.1) 为准；两章的曲率、变分恒等式和例题均在正文中证明并计算。
- John M. Lee，[Introduction to Smooth Manifolds](https://link.springer.com/book/10.1007/978-1-4419-9982-5)，第 2 版，Springer，2013，定理 9.12（Fundamental Theorem on Flows，第 212 页）。第十一章使用的外部输入是其局部部分：光滑向量场在一个初值附近时，积分曲线在共同的小时间区间内依赖时间与初值光滑。这用于构造真正的测地线变分；不重证光滑流定理，也不使用其最大定义域的结论。

## 第十二、十三章

- John M. Lee，[The Levi-Civita Connection](https://link.springer.com/chapter/10.1007/978-3-319-91755-9_5)（第 5 章，第 115–150 页）及 [Geodesics and Distance](https://link.springer.com/chapter/10.1007/978-3-319-91755-9_6)（第 6 章，第 151–191 页），见 *Introduction to Riemannian Manifolds* 第 2 版。对照指数映射、法坐标、Gauss 引理与 Hopf–Rinow 的阅读位置。正文沿用第十一章的局部光滑流输入，写出初值依赖如何沿有限时间接起来，并在正文中证明局部最短性和 Hopf–Rinow，不把这两个结论作为外部输入。

## 第五十四与五十五章

- L. C. Evans，[Partial Differential Equations](https://doi.org/10.1090/gsm/019)，第 2 版，AMS，2010，§5.5（Traces）、§5.7（Compactness）。本书使用光滑边界的 Sobolev 迹及 Rellich 紧嵌入：$H^1(M)$ 的迹连续满射到 $H^{1/2}(\Sigma)$、核为 $H^1_0(M)$；紧流形及其边界上，较高阶的 Sobolev 空间紧嵌入到所用的较低阶空间。基本边界迹的半阶估计和有界右逆可在局部半空间用 Fourier 延拓得到，见本书库《数学分析》超平面分数阶 Sobolev 迹一章；用有限边界图和单位分解拼接即可。以上使用的光滑正权与无权范数等价。
- J.-L. Lions、E. Magenes，*Non-Homogeneous Boundary Value Problems and Applications*，卷 I，Springer，1972，第二章（非齐次椭圆边值问题，书目定位至章）。第五十四、五十五章使用的是光滑紧流形上的局部椭圆正则性：对 $L_f$ 调和的 $H^1$ 解，$H^{j+1/2}$ Dirichlet 数据给 $H^{j+1}(M)$（整数 $j\ge1$）；$H^{j+1/2}$ 弱 Neumann 数据给 $H^{j+2}(M)$（整数 $j\ge0$）。闭边界上的 $P=-L_f^\Sigma$ 则满足 $Pz\in H^s$ 且 $z\in H^1$ 时 $z\in H^{s+2}$（此处只用 $s=-1/2,1/2,3/2,\ldots$；可在每个分支保留其常数核，无需假定方程可逆）。在光滑图中主部一致椭圆，Dirichlet 或普通法向导数是这里的边界条件；正的光滑权重只改变低阶项和积分测度。这里只调用光滑正则性提升，不用这些定理替代两章中的变分存在性和谱论证。

## 第五十六与五十七章

- 第五十六章对零边值、光滑右端项的加权 Dirichlet 弱解使用光滑至边界的椭圆正则性，与前两章一样参照 Lions–Magenes 卷 I 第二章；在这里只提升正则性，不从外部引入任何区域变分公式。
- Klaus Deimling，[Nonlinear Functional Analysis](https://doi.org/10.1007/978-3-662-00547-7)，Springer，1985，§15.1（经典隐函数定理）。所用版本：若 Banach 空间之间的 $C^1$ 映射 $\mathcal F(t,x)$ 在 $(0,x_0)$ 取零，且对未知量 $x$ 的导数在该点为有界同构，则在 $t=0$ 邻域存在唯一经过 $x_0$ 的局部 $C^1$ 解支。第五十七章自行验证该同构，用它取得单重值的可微分支；边界形状导数在正文推导。

## 第五十八与五十九章

- Friedemann Brock，*An Isoperimetric Inequality for Eigenvalues of the Stekloff Problem*，ZAMM 81 (2001), 69–71。第 59.1 节证明的是首个正特征值的定体积比较，不调用原文作为外部定理，也不讨论其涉及其他特征值的不等式。第五十八章的一阶谱簇矩阵则由紧自伴谱论和原特征空间的投影直接推出。

## 第六十与六十一章

- Christian Pommerenke，[Boundary Behaviour of Conformal Maps](https://doi.org/10.1007/978-3-662-02770-7)，Springer，1992，第 3 章（边界可微性，Kellogg–Warschawski 定理）。配合 Riemann 映射定理，使用的版本是：带光滑 Jordan 边界的有界单连通平面区域到圆盘的保角同构延至光滑闭包微分同胚，导数在边界也不为零。第六十章只据此选择圆盘坐标，测度平衡及等号不调用外部谱定理。
- Brouwer 不动点定理的闭圆盘版本：每个闭圆盘到自身的连续映射都有不动点。可在本书库《点集拓扑》第六十一章（Sperner 奇偶性与单纯形不动点）读到单纯形证明；闭圆盘与闭二维单纯形同胚。本章用它排除闭圆盘对圆周的连续回缩。
- Robert Weinstock，*Inequalities for a Classical Eigenvalue Problem*，Journal of Rational Mechanics and Analysis 3 (1954), 745–753，作为无权史料定位。两章的边界密度比较、圆环精确计算及反例皆在正文建立。

## 第六十二与六十三章

- Jürgen Jost，[Compact Riemann Surfaces](https://doi.org/10.1007/978-3-540-33067-7)，第 3 版，Springer，2006，等温坐标与一致化：任一光滑定向曲面度量在局部定义与其相容的复结构；拓扑球面的这一复结构与 Riemann 球面双全纯等价。因此第六十二章可选与任意光滑球面度量保角的圆球参数化，但不把一致化纳入本章证明。
- 本书库《黎曼曲面》第十一章定理 11.2（Riemann–Roch）和第二十三章（分歧覆盖）。第六十三章使用紧黎曼曲面的公式 $\ell(D)-\ell(K-D)=\deg D+1-\gamma$，并只在正则值外不存在临界点处按拓扑覆盖换元。可对照 Otto Forster，[Lectures on Riemann Surfaces](https://www.ed.math.lmu.de/m/~forster/books/riem/riemsurf.html) 中全纯映射、Riemann–Roch 的对应章节。
- Hersch 界及 Yang–Yau 度数构造的史料：Joseph Hersch，*Quatre propriétés isopérimétriques de membranes sphériques homogènes*，C. R. Acad. Sci. Paris Sér. A–B 270 (1970), A1645–A1648；Paul C. Yang、Shing-Tung Yau，*Eigenvalues of the Laplacian of compact Riemann surfaces and minimal submanifolds*，Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 7 (1980), 55–63。此处自行推导球的锐界、按映射次数的比较及 Riemann–Roch 的粗亏格界；不把 (63.3) 当作最强亏格界。

## 第六十四与六十五章

- Tsunero Takahashi，[Minimal immersions of Riemannian manifolds](https://doi.org/10.2969/jmsj/01840380)，J. Math. Soc. Japan 18 (1966), 380–385。第六十四章的判据从浸入 Gauss 公式及位置向量的 Laplace 恒等式完整推出，文献用于历史定位。
- Ahmad El Soufi、Saïd Ilias，*Extremal metrics for the first eigenvalue of the Laplacian in a conformal class*，Proc. Amer. Math. Soc. 131 (2003), 1611–1618。第六十五章采用闭曲面、首个正值的版本，由多重谱分裂及有限维凸分离完整证明保角一阶条件；不把判据升格为一般度量变化的极值证明。

## 第六十六与六十七章

- Ailana Fraser、Richard Schoen，*Sharp eigenvalue bounds and minimal surfaces in the ball*，Inventiones Mathematicae 203 (2016), 823–890，作为自由边界与临界悬链面谱几何的原始研究来源。本书只使用正文中独立推出的面积第一变分、坐标边界条件和悬链面显式谱；不调用任意圆环度量上的全局最优性或其分类定理。

## 第六十八与六十九章

- 第六十八章 (68.3) 的正则性延用第 54–56 章的 Lions–Magenes 卷 I 第二章光滑椭圆边值理论；在这里使用有右端项的弱 Neumann 版本：若解属于 $H^{j+1}(M)$、内部右端属于 $H^j(M)$，普通法向导数数据属于 $H^{j+1/2}(\Sigma)$，则解属于 $H^{j+2}(M)$（整数 $j\ge0$）。系数与边界均光滑，此处右端为光滑势乘未知量，边界数据为未知量迹的常数倍，故从 $H^1$ 可依次提升到所有阶。第二变分、指标、悬链面各角频模式及核的计算均不调用外部几何分类定理。

## 第七十与七十一章

- James Simons，*Minimal varieties in Riemannian manifolds*，Annals of Mathematics 88 (1968), 62–105；S. S. Chern、M. do Carmo、S. Kobayashi，*Minimal submanifolds of a sphere with second fundamental form of constant length*，载 *Functional Analysis and Related Fields*，Springer，1970, 59–75。作为 Simons 恒等式及球面夹逼刚性的历史定位。正文只处理余维一的极小浸入，自行计算张量恒等式，再接第三十八章的环境分布方法；不调用高余维夹逼或一般等参超曲面分类。

## 第七十二与七十三章

- R. Schoen、L. Simon、S.-T. Yau，*Curvature estimates for minimal hypersurfaces*，Acta Mathematica 134 (1975), 275–288，作为稳定极小超曲面曲率积分估计的历史定位。本书在第七十三章自行推导带内在体积增长假设的低维平坦性，不使用更强的稳定性和 Bernstein 分类定理。
- 第 73.5 题采用 Sard 定理的实值光滑函数版本：光滑有限维流形上的临界值集合在实数中测度为零，因而正则半径可取稠密。见 John M. Lee，*Introduction to Smooth Manifolds*（第 2 版，Springer，2013），第 6 章（Sard 定理）。散度计算只在横截的球面上进行，再以包含关系推广到其他半径。

## 第七十四与七十五章

- L. C. Evans、R. F. Gariepy，*Measure Theory and Fine Properties of Functions*，修订版，CRC Press，2015，第三章（Area and Coarea Formula，余面积公式）。此处只调用光滑流形上的实值局部 Lipschitz 余面积版本：对可积非负函数 $v$，$\int_M v|\nabla\rho|\,dV_g=\int_{\mathbb R}\int_{\rho^{-1}(r)}v\,dS_g\,dr$（正则层使用诱导面积，其他层按 Hausdorff 测度）。适用在局部坐标并用单位分解拼接；在梯度非零的集合取 $v=|\nabla\rho|^{-1}$ 并乘示性函数，可得到分层体积。临界集的零体积、绝对连续性及全部比较推导在正文验证。Sard 定理的版本见第 73.5 题的来源说明。

## 第七十六与七十七章

- Robert Osserman，*A Survey of Minimal Surfaces*，第 2 版，Dover，1986（经典极小曲面的全纯表示、Gauss 映射与总曲率讨论）。两章的空向量一形式、零极点条件、诱导度量、周期、各显式参数及总曲率均从正文及练习的计算得到；文献用于继续阅读；正文不调用外部分类定理。

## 第七十八与七十九章

- 继续参见 Osserman，*A Survey of Minimal Surfaces*，第 2 版，Dover，1986（有限总曲率、紧化与经典低度数例子）。本书在这两章中**预先假设**复结构已有紧曲面去有限点的表示、Weierstrass 数据已亚纯延拓；并未调用完备有限总曲率的一般亚纯紧化定理。
- 紧曲面 Riemann–Roch、典范除子次数及全纯映射次数的输入已在第六十三章来源中记录；紧曲面的留数定理可参照同一来源的 Forster *Lectures on Riemann Surfaces* 及书库《黎曼曲面》的主部与留数章节。这里的端部阶数、完备性判据、周期约束及低次数分类均直接推导。

## 第九十四与九十五章

- Grigori Perelman，*The entropy formula for the Ricci flow and its geometric applications*，arXiv:math/0211159，2002（原始历史书目，约化距离和约化体积）。这两章自行推导重新参数化、最小路径基本存在、内部/端点及二阶变分的光滑域比较；不把原文的全局弱次解或约化体积单调性作为已证结论。

## 第九十六与九十七章

- 延续上一组的 Perelman 约化距离历史书目。全局紧闭情形不调用现成割集弱导数定理，而通过任意极小路径所给的局部光滑支撑与标准线性抛物方程比较，独立证明正时间积分单调；短时归一和模型极限均在本文推导。未扩大至非紧流或一般等号刚性。

## 第九十八与九十九章

- 《数学分析》第 107.3 节（多维 Sobolev 嵌入，取 $p=2<n$）；本文通过有限坐标单位分解给出闭流形上的版本。另使用坐标 Lipschitz 函数几乎处处可微及标准非负卷积近似，本文明确把截断测试的 $H^1$、一致及熵收敛与正化步骤写出。Perelman 熵传播按本书第四十七章已证单调性；后续不塌缩和 Nash 界在正文直接推导，不从外部引用完整非塌缩定理。

## 第一百零二至第一百零五章

- W.-X. Shi，*Deforming the metric on complete Riemannian manifolds*，Journal of Differential Geometry 30 (1989), 223–301（历史书目）。本文针对已有紧闭光滑流，从完整曲率演化及张量交换自行推导全阶全局导数估计，不调用非紧或有截断的局部 Shi 定理。
- 第一百零五章唯一额外存在性输入为经典拟线性严格抛物系统的光滑短时初值理论（可参照 M. E. Taylor，*Partial Differential Equations III: Nonlinear Equations* 的非线性抛物方程部分，书目定位到主题）。使用范围限于紧无边界流形上正定初值、光滑系数、共享正定主部矩阵的系统；第八十八章已经推导 Ricci–DeTurck 的对应主符号。本文不重证一般抛物定理，不据此声称 Ricci 流的非紧唯一性，而自行证明固定流形上的有界曲率光滑极限、拉回与各阶端点拼接。

## 第一百零六与第一百零七章

- J. Cheeger、M. Gromov、M. Taylor，*Finite propagation speed, kernel estimates for functions of the Laplace operator, and the geometry of complete Riemannian manifolds*，J. Differential Geometry 17 (1982), 15–53（局部曲率和球体积下界的注入半径估计）。本文只使用半径一归一版本的正下界，独立证明共轭半径比较与尺度传递，不冒充证明整个注入半径定理。
- 尖点 Cheeger–Gromov 静态光滑紧性标准定理；可对照 R. S. Hamilton，*A compactness property for solutions of the Ricci flow*，J. Differential Geometry 41 (1995), 545–572 中与紧性有关的几何输入。本文明确使用完整曲率全阶界及基点注入半径下界的静态完备尖点版本，随后自行证明固定比较映射的时空导数界与对角收敛、古老极限完备性及非塌缩传递，并不直接调用完整 Ricci 流紧性定理替代正文。

## 第一百零八与第一百零九章

- 继续使用第一百零五章明确的经典严格抛物系统短时初值定理，施用于身份映射附近以指数映射参数化的调和映射热流。张力场公式、短时微分同胚性、推送普通 Ricci 流的规范符号、修正系统差能量及普通/归一化流唯一性均在正文独立推出，不另引用完整 Ricci 流唯一性定理。

## 第一百一十与第一百一十一章

- 使用闭紧光滑度量的 Rellich 紧嵌入、标准 L^q 椭圆正则性及 W^{2,q} Sobolev、Hölder Schauder 提升（可对照 L. C. Evans，*Partial Differential Equations* 第 2 版中 Sobolev 空间与线性椭圆方程章节；闭流形版本通过有限局部坐标及光滑正定系数得到）。正文从极小列与明确对数增长独立取得弱方程及有限步正则性提升；对数非线性零点处不调用有界系数的强最大值原理，而自行构造环域正屏障。Perelman W 单调性沿用本书第47章证明，等号与规范缩放在正文推出。

## 第一百一十二与第一百一十三章

- A. Newlander、L. Nirenberg，*Complex analytic coordinates in almost complex manifolds*，Annals of Mathematics 65 (1957), 391–404（光滑几乎复结构的可积性定理）。本文只在从平行几乎复结构的 Nijenhuis 张量消失推出局部复坐标存在时使用该深输入；已给复坐标的闭基本形式—平行复结构等价、连接与曲率、Ricci 行列式以及 Fubini–Study 模型均直接计算。
- D. Huybrechts，*Complex Geometry: An Introduction*，Springer，2005（Kähler 度量与曲率的阅读定位）。本文固定复双线性度量的 $h=g(\partial_i,\partial_{\bar j})$ 规范，标准 Euclidean 度量给 $h=I/2$，Fubini–Study 系数随该规范计算。

## 第一百一十四与第一百一十五章

- 第一百一十四章的势族构造、复 Monge–Ampère 等价及唯一性比较均由前两章和 Stokes 恒等式推导，不调用 Calabi 猜想的存在定理或全局势表示定理。第一百一十五章额外使用经典完全非线性标量严格抛物方程的光滑短时初值理论（参照 N. V. Krylov，*Nonlinear Elliptic and Parabolic Equations of the Second Order*，Reidel，1987，非线性抛物方程部分；也可通过线性抛物求解理论和局部反函数方法建立光滑短时解）。正文明确要求在初值二阶 jet 附近严格椭圆并保持容许分支，不从第105章拟线性输入直接推出一般完全非线性存在。Kähler 保持、势的时间积分及同调必要界自行证明；不声明任意移动 Kähler 类的反向全局延拓结论。

## 近年研究导读所据资料

**Otis Chodosh, Chao Li, Paul Minter, Douglas Stryker, Stable minimal hypersurfaces in R^5**

arXiv:2401.01492 (2024), v3 2025-11-05。Annals of Mathematics 204(1), 2026，DOI 10.4007/annals.2026.204.1.5；作者主页及 Cambridge 仓储确认期刊信息。

阅读定位为 Introduction, Theorem 1.1。

原始定理的数学条件、内容、例子与适用边界详见 [近年研究导读](FRONTIER.md)。

## 一手资料

- [原文或作者入口 1](https://doi.org/10.4007/annals.2026.204.1.5)
- [原文或作者入口 2](https://arxiv.org/html/2401.01492v3)
- [原文或作者入口 3](https://web.stanford.edu/~ochodosh/)
