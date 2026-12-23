# 外微分与积分

先处理一个可完全计算的例子，再建立外微分与积分的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [从线积分到 Green 公式](01_exterior_calculus_foundations.md)
2. [星形区域中的闭形式为什么可积分](02_exact_one_forms_on_star_shaped_sets.md)
3. [把曲线换个参数为什么不改积分](03_pullback_and_boundary.md)
4. [闭一形式绕孔一圈会怎样](04_integrals_forms_on_annulus.md)
5. [三角形上的 Stokes 公式](05_stokes_on_planar_triangles.md)

6. [任意维的外微分与同伦算子](06_differential_forms_and_homotopy_operator.md)
7. [定向积分与流形上的 Stokes 定理](07_oriented_integration_and_stokes_theorem.md)
8. [沿圆周积分为什么能读出 de Rham 上同调](08_de_rham_cohomology_homotopy_and_circle.md)
9. [从两张开集拼出球面的 de Rham 上同调](09_de_rham_mayer_vietoris_and_spheres.md)
10. [加上紧支集条件以后，为什么只剩一个顶次积分](10_compact_support_homotopy_and_top_de_rham_cohomology.md)
11. [映射覆盖一个点几次，为什么必须带方向来计数](11_proper_maps_and_oriented_degree.md)
12. [从局部原像的差，读出全域的 de Rham 类](12_cech_de_rham_and_good_covers.md)
13. [普通形式与紧支集形式怎样配成一对](13_integration_pairing_and_de_rham_duality.md)
14. [先沿纤维积分，外微分的边界项从哪里来](14_fiber_integration_and_vertical_stokes.md)
15. [每根法纤维都积分成一，怎样用形式代表子流形](15_thom_isomorphism_and_normal_forms.md)
16. [把丛上的密度拉回零截面，为什么能数出截面的零点](16_euler_forms_and_signed_zeros.md)
17. [沿每个球面积出一，为什么全局闭形式未必存在](17_sphere_bundle_gysin_and_angular_forms.md)
18. [两个流形做成乘积，闭形式能不能按坐标拆开](18_de_rham_kunneth_via_mayer_vietoris.md)
19. [积空间上的紧支集，怎样在沿纤维积分时保留下来](19_compact_support_kunneth_and_fiber_homotopy.md)
20. [同一份微分形式怎样既能求变化，也能求能量](20_hodge_star_codifferential_and_harmonic_forms.md)
21. [在平直环面上，把每种频率分成两种方向](21_flat_torus_hodge_decomposition_and_periods.md)
22. [Weitzenböck 公式与曲率的 Bochner 消失论证](22_weitzenbock_curvature_energy_and_bochner_vanishing.md)
23. [一般紧流形上的 Hodge 分解与 Green 算子](23_compact_hodge_decomposition_via_energy_and_green_operator.md)
24. [为什么 Kähler 度量把调和形式分成两种次数](24_kahler_identities_and_hodge_bidegrees.md)
25. [双微分势与紧 Kähler 流形的形式性](25_ddc_lemma_potentials_and_formality.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第八、九章从闭形式与恰当形式定义 de Rham 上同调，计算圆周及球面，并用配分单位显式构造连接映射。接下来可比较在更一般流形上积分怎样给出同调上的配对。

第十二、十三章用 Čech–de Rham 双复形比较好覆盖的神经与形式上同调，再沿普通和紧支集的 Mayer–Vietoris 序列证明积分配对的 Poincaré 对偶。

第十四章定义有竖向紧支集的定向纤维积分，逐项导出 Stokes 符号；第十五章用一维同伦与 Mayer–Vietoris 证明 Thom 同构，并构造嵌入子流形的积分代表。

第十六章把 Thom 类拉回为 Euler 类，建立横截零点的带号计数；第十七章用圆盘束的相对形式导出球丛的 Gysin 序列、边界符号和全局角形式。

第十八章用普通 Mayer–Vietoris 证明 de Rham Künneth 公式，并沿紧纤维读出分量；第十九章用保紧支集的显式链同伦和零延拓证明相应紧支集乘积公式。

第二十章经度量和 Hodge 星构造外微分伴随并核对边界符号；第二十一章逐频给出平直环面的调和、恰当与余恰当分解，以及可计算的周期读数。

第二十二章从 Clifford 关系得到 Weitzenböck 能量式、Ricci 和常曲率的消失结论；第二十三章用紧嵌入与弱变分逆构造一般紧流形的 Green 算子，证明 Hodge 分解。

第二十四章用局部楔乘与缩并建立 Kähler 恒等式和 Hodge 双次数；第二十五章写出双微分势的 Green 公式，并由两个拟同构证明实 de Rham 代数的形式性。
